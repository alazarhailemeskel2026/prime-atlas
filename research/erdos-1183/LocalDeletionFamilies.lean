import LocalDeletionEvents
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite families of marker witnesses

A family covers an undesired condition if one of its events occurs whenever
the condition holds. The budget B bounds its total activity, while d(v)B
bounds the amount at proposal v. Supports lie inside a prescribed pool.
An empty index type is allowed when the condition cannot hold.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion

structure Family (V : Type) where
  Key : Type
  [finite : Fintype Key]
  event : Key → Event V

attribute [instance] Family.finite

namespace Family

variable {V I : Type} [Fintype V] [DecidableEq V]

def total (C : Family V) (T : Trial V) : ℝ := ∑ j, (C.event j).charge T

def load (C : Family V) (T : Trial V) (v : V) : ℝ :=
  ∑ j, if v ∈ (C.event j).support then (C.event j).charge T else 0

theorem total_nonneg (C : Family V) (T : Trial V) : 0 ≤ C.total T :=
  sum_nonneg fun _ _ => Event.charge_nonneg _ _

theorem load_nonneg (C : Family V) (T : Trial V) (v : V) : 0 ≤ C.load T v := by
  apply sum_nonneg
  intro j _
  split
  · exact Event.charge_nonneg _ _
  · exact le_rfl

theorem load_le_total (C : Family V) (T : Trial V) (v : V) : C.load T v ≤ C.total T := by
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact Event.charge_nonneg _ _

/-- Global and site-specific budgets for a cover. -/
structure Covers (C : Family V) (T : Trial V) (U : V → Prop)
    (P : (V → Bool) → Prop) (B : ℝ) (d : V → ℝ) : Prop where
  nonempty : ∀ j, (C.event j).support.Nonempty
  pool : ∀ j, ∀ v ∈ (C.event j).support, U v
  detects : ∀ x, P x → ∃ j, x ∈ (C.event j).bad
  budget : C.total T ≤ B
  site : ∀ v, C.load T v ≤ d v * B

variable {C D : Family V} {U W : V → Prop} {P Q : (V → Bool) → Prop}
  {B H : ℝ} {d : V → ℝ} {T : Trial V}

theorem Covers.budget_nonneg (h : C.Covers T U P B d) : 0 ≤ B :=
  (C.total_nonneg T).trans h.budget

theorem Covers.outside (h : C.Covers T U P B d) {v : V} (hv : ¬ U v) :
    C.load T v = 0 := by
  exact sum_eq_zero fun j _ => if_neg fun hm => hv (h.pool j v hm)

theorem Covers.enlarge (h : C.Covers T U P B d) (hw : ∀ v, U v → W v)
    (hq : ∀ x, Q x → P x) (hb : B ≤ H) (hd : ∀ v, 0 ≤ d v) :
    C.Covers T W Q H d :=
  ⟨h.nonempty, fun j v hv => hw v (h.pool j v hv),
    fun x hx => h.detects x (hq x hx), h.budget.trans hb,
    fun v => (h.site v).trans (mul_le_mul_of_nonneg_left hb (hd v))⟩

/-- Single witness. -/
def single (e : Event V) : Family V where
  Key := Unit
  event _ := e

theorem single_covers (e : Event V) (hne : e.support.Nonempty)
    (hu : ∀ v ∈ e.support, U v) (hp : ∀ x, P x → x ∈ e.bad)
    (hb : e.charge T ≤ B) (hd : ∀ v, 0 ≤ d v)
    (hd' : ∀ v ∈ e.support, 1 ≤ d v) : (single e).Covers T U P B d := by
  have he : (single e).total T = e.charge T := by simp [total,single]
  refine ⟨fun _ => hne, fun _ => hu, fun x hx => ⟨(), hp x hx⟩, he.le.trans hb, ?_⟩
  intro v
  by_cases hv : v ∈ e.support
  · refine ((single e).load_le_total T v).trans ((he.le.trans hb).trans ?_)
    exact le_mul_of_one_le_left ((e.charge_nonneg T).trans hb) (hd' v hv)
  · have hz : (single e).load T v = 0 := by simp [load,single,hv]
    rw [hz]
    exact mul_nonneg (hd v) ((e.charge_nonneg T).trans hb)

/-- A disjoint union of index types. The underlying events can overlap. -/
def add (C D : Family V) : Family V where
  Key := C.Key ⊕ D.Key
  event := Sum.elim C.event D.event

theorem total_add (C D : Family V) (T : Trial V) :
    (C.add D).total T = C.total T + D.total T := by
  simp only [total, add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem load_add (C D : Family V) (T : Trial V) (v : V) :
    (C.add D).load T v = C.load T v + D.load T v := by
  simp only [load, add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem Covers.add (h : C.Covers T U P B d) (k : D.Covers T U Q H d) :
    (C.add D).Covers T U (fun x => P x ∨ Q x) (B + H) d := by
  constructor
  · rintro (i|i)
    · exact h.nonempty i
    · exact k.nonempty i
  · rintro (i|i)
    · exact h.pool i
    · exact k.pool i
  · rintro x (hp|hq)
    · obtain ⟨i, hi⟩ := h.detects x hp
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := k.detects x hq
      exact ⟨Sum.inr i, hi⟩
  · rw [total_add]
    exact add_le_add h.budget k.budget
  · intro v
    rw [load_add, mul_add]
    exact add_le_add (h.site v) (k.site v)

variable [Fintype I]

/-- Choose an index i, then a witness of that family. -/
def choose (A : I → Family V) : Family V where
  Key := Σ i, (A i).Key
  event k := (A k.1).event k.2

theorem total_choose (A : I → Family V) (T : Trial V) :
    (choose A).total T = ∑ i, (A i).total T := by
  simp only [total, choose, Fintype.sum_sigma]

theorem load_choose (A : I → Family V) (T : Trial V) (v : V) :
    (choose A).load T v = ∑ i, (A i).load T v := by
  simp only [load, choose, Fintype.sum_sigma]

theorem covers_choose {A : I → Family V} {condition : I → (V → Bool) → Prop}
    (h : ∀ i, (A i).Covers T U (condition i) B d) :
    (choose A).Covers T U (fun x => ∃ i, condition i x) (Fintype.card I * B) d := by
  refine ⟨fun j => (h j.1).nonempty j.2, fun j => (h j.1).pool j.2, ?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩
    obtain ⟨j,hj⟩ := (h i).detects x hi
    exact ⟨⟨i,j⟩,hj⟩
  · rw [total_choose]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => (h i).budget)
  · intro v
    rw [load_choose]
    refine le_trans (sum_le_sum (s := univ) (fun i _ => (h i).site v)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]

/-- Any family with the marker site budgets can be avoided. -/
theorem avoid_all (C : Family V) (T : Trial V) (hne : ∀ j, (C.event j).support.Nonempty)
    (hs : ∀ v, C.load T v ≤ T.τ * T.r v) :
    ∃ x, ∀ j, x ∉ (C.event j).bad := by
  let S := fun j => (C.event j).support
  let bad := fun j => (C.event j).bad
  have hl : PredictableSigns.Localized bad univ S := fun j _ => (C.event j).reads
  have ht : T.τ ≤ 1 / 2 := by linarith [T.small]
  have hsite : ∀ v,
      (∑ i ∈ univ with v ∈ S i, Law.markerCharge T.r T.valid T.τ S bad i) ≤ T.τ * T.r v := by
    intro v
    rw [sum_filter]
    exact hs v
  obtain ⟨x,hx⟩ := Law.marker_exists T.r T.valid ht hl (fun j _ => hne j) hsite
  exact ⟨x, fun j => hx j (mem_univ j)⟩

#print axioms Covers.add
#print axioms covers_choose
#print axioms avoid_all

end Family
end LocalDeletion
