import LocalDeletionFamilies
import Mathlib.Data.Finset.Powerset

/-!
# Simultaneous witnesses in pairwise disjoint pools

For a fixed list of distinct records, select a witness on each record.
Each resulting event demands all of them. Total charge is bounded by the
product of the record budgets. A restriction to one proposal costs its
ratio d(v) only once, since at most one record can use that proposal.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Family

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- All choices of one event per record. -/
def bundle (C : I → Family V) : Family V where
  Key := ∀ i, (C i).Key
  event k := Event.together (fun i => (C i).event (k i)) univ

variable {C : I → Family V} {T : Trial V} {U : I → V → Prop}
  {P : I → (V → Bool) → Prop} {B : I → ℝ} {d : V → ℝ}

/-- No proposal is used by two different records. -/
def Separate (U : I → V → Prop) : Prop :=
  ∀ i j v, U i v → U j v → i = j

theorem bundle_mem {k : ∀ i, (C i).Key} {v : V} :
    v ∈ ((bundle C).event k).support ↔ ∃ i, v ∈ ((C i).event (k i)).support := by
  simp only [bundle, Event.mem_support, mem_univ, true_and]

theorem bundle_charge (h : ∀ i, (C i).Covers T (U i) (P i) (B i) d) (hu : Separate U)
    (k : ∀ i, (C i).Key) :
    ((bundle C).event k).charge T = ∏ i, ((C i).event (k i)).charge T := by
  apply Event.charge_together
  intro i _ j _ hne
  exact Finset.disjoint_left.mpr fun v hi hj =>
    hne (hu i j v ((h i).pool (k i) v hi) ((h j).pool (k j) v hj))

theorem bundle_total (h : ∀ i, (C i).Covers T (U i) (P i) (B i) d)
    (hu : Separate U) : (bundle C).total T ≤ ∏ i, B i := by
  have ht : (bundle C).total T = ∏ i, (C i).total T := by
    rw [total]
    change (∑ k : ∀ i, (C i).Key, ((bundle C).event k).charge T) = _
    simp_rw [bundle_charge h hu]
    exact (Fintype.prod_sum (κ := fun i => (C i).Key)
      (fun i k => ((C i).event k).charge T)).symm
  rw [ht]
  exact prod_le_prod (fun i _ => (C i).total_nonneg T) fun i _ => (h i).budget

theorem bundle_load (h : ∀ i, (C i).Covers T (U i) (P i) (B i) d)
    (hu : Separate U) (hd : ∀ v, 0 ≤ d v) (v : V) :
    (bundle C).load T v ≤ d v * ∏ i, B i := by
  by_cases hv : ∃ i, U i v
  · obtain ⟨j,hj⟩ := hv
    let a : ∀ i, (C i).Key → ℝ := fun i k =>
      if i = j ∧ v ∉ ((C i).event k).support then 0 else ((C i).event k).charge T
    have hn (i) (k : (C i).Key) : 0 ≤ a i k := by
      dsimp only [a]
      split
      · exact le_rfl
      · exact Event.charge_nonneg _ _
    have hb (i : I) :
        (∑ k, a i k) ≤ (if i = j then d v else 1) * B i := by
      by_cases he : i = j
      · subst i
        simpa [a, load] using (h j).site v
      · simpa only [a,he,false_and,if_false,one_mul,total] using (h i).budget
    have he (k : ∀ i, (C i).Key) :
        (if v ∈ ((bundle C).event k).support then ((bundle C).event k).charge T else 0) =
          ∏ i, a i (k i) := by
      by_cases hm : v ∈ ((bundle C).event k).support
      · rw [if_pos hm, bundle_charge h hu]
        obtain ⟨i,hi⟩ := bundle_mem.mp hm
        have hij := hu i j v ((h i).pool (k i) v hi) hj
        subst i
        refine prod_congr rfl fun l _ => ?_
        exact (if_neg (show ¬(l = j ∧ v ∉ ((C l).event (k l)).support) from
          fun hp => hp.2 (hp.1.symm ▸ hi))).symm
      · rw [if_neg hm]
        have hj' : v ∉ ((C j).event (k j)).support := fun hh => hm (bundle_mem.mpr ⟨j,hh⟩)
        exact (prod_eq_zero (mem_univ j) (show a j (k j) = 0 from if_pos ⟨rfl,hj'⟩)).symm
    rw [load]
    calc
      _ = ∑ k : ∀ i, (C i).Key, ∏ i, a i (k i) := sum_congr rfl (fun k _ => he k)
      _ = ∏ i, ∑ k, a i k := (Fintype.prod_sum a).symm
      _ ≤ ∏ i, (if i = j then d v else 1) * B i :=
        prod_le_prod (fun i _ => sum_nonneg fun k _ => hn i k) (fun i _ => hb i)
      _ = _ := by rw [prod_mul_distrib]; simp
  · have hz : (bundle C).load T v = 0 := by
      refine sum_eq_zero fun k _ => if_neg ?_
      intro hm
      obtain ⟨i,hi⟩ := bundle_mem.mp hm
      exact hv ⟨i,(h i).pool (k i) v hi⟩
    rw [hz]
    exact mul_nonneg (hd v) (prod_nonneg fun i _ => (h i).budget_nonneg)

/-- The witness rule for a conjunction on a nonempty list of records. -/
theorem covers_bundle [Nonempty I] (h : ∀ i, (C i).Covers T (U i) (P i) (B i) d)
    (hu : Separate U) (hd : ∀ v, 0 ≤ d v) :
    (bundle C).Covers T (fun v => ∃ i, U i v) (fun x => ∀ i, P i x) (∏ i, B i) d := by
  refine ⟨?_, ?_, ?_, bundle_total h hu, bundle_load h hu hd⟩
  · intro k
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨v,hv⟩ := (h i).nonempty (k i)
    exact ⟨v,bundle_mem.mpr ⟨i,hv⟩⟩
  · intro k v hv
    obtain ⟨i,hi⟩ := bundle_mem.mp hv
    exact ⟨i,(h i).pool (k i) v hi⟩
  · intro x hx
    have hs := fun i => (h i).detects x (hx i)
    let k := fun i => Classical.choose (hs i)
    exact ⟨k, Event.mem_together.mpr fun i _ => Classical.choose_spec (hs i)⟩

#print axioms bundle_load
#print axioms covers_bundle

end Family
end LocalDeletion
end

/-!
# Threshold witnesses for distinct records

Choosing t simultaneous records uses unordered subsets, giving the
binomial coefficient exactly. Each record can have its own witness list,
support pool and condition. A common budget and a common site ratio bound
both the total and restricted charges, with no extra factor of t.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Family

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Unordered choices of t distinct records. -/
abbrev Selections (I : Type) [Fintype I] (t : ℕ) := ↥((univ : Finset I).powersetCard t)

/-- Select t records and one witness on each. -/
def select (C : I → Family V) (t : ℕ) : Family V :=
  choose (fun D : Selections I t => bundle (fun j : ↥D.val => C j.val))

/-- Number of records meeting a condition. -/
def count (P : I → Prop) : ℕ := (univ.filter P).card

omit [DecidableEq I] in
theorem count_mono {P Q : I → Prop} (h : ∀ i, P i → Q i) : count P ≤ count Q :=
  card_le_card fun {i} hi => mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩

omit [DecidableEq I] in
theorem count_ge {P : I → Prop} {t : ℕ} (h : t ≤ count P) :
    ∃ D : Selections I t, ∀ i : ↥D.val, P i.val := by
  obtain ⟨D,hD,hc⟩ := exists_subset_card_eq (show t ≤ (univ.filter P).card from h)
  exact ⟨⟨D,mem_powersetCard.mpr ⟨subset_univ D,hc⟩⟩,
    fun i => (mem_filter.mp (hD i.property)).2⟩

variable {C : I → Family V} {T : Trial V} {U : I → V → Prop}
  {P : I → (V → Bool) → Prop} {B : ℝ} {d : V → ℝ}

/-- Threshold rule. When t exceeds the number of records the
event family is empty and both budgets vanish. -/
theorem covers_select {t : ℕ} (ht : 0 < t)
    (h : ∀ i, (C i).Covers T (U i) (P i) B d)
    (hu : Separate U) (hd : ∀ v, 0 ≤ d v) :
    (select C t).Covers T (fun v => ∃ i, U i v)
      (fun x => t ≤ count (fun i => P i x))
      ((Nat.choose (Fintype.card I) t : ℝ) * B ^ t) d := by
  let A := fun D : Selections I t => bundle (fun j : ↥D.val => C j.val)
  let Q := fun D : Selections I t => fun x => ∀ j : ↥D.val, P j.val x
  have hf (D : Selections I t) :
      (A D).Covers T (fun v => ∃ i, U i v) (Q D) (B ^ t) d := by
    have hcard : Fintype.card ↥D.val = t := (Fintype.card_coe _).trans
      (mem_powersetCard.mp D.property).2
    haveI : Nonempty ↥D.val := Fintype.card_pos_iff.mp (by rw [hcard]; exact ht)
    have hU : Separate (fun j : ↥D.val => U j.val) :=
      fun i j v hi hj => Subtype.ext (hu i.val j.val v hi hj)
    have hh := covers_bundle (I := ↥D.val) (C := fun j => C j.val)
      (T := T) (U := fun j => U j.val) (P := fun j => P j.val)
      (B := fun _ => B) (fun j => h j.val) hU hd
    apply hh.enlarge _ (fun x hx => hx) _ hd
    · rintro v ⟨j,hj⟩
      exact ⟨j.val,hj⟩
    · rw [prod_const,card_univ,hcard]
  have hsize : Fintype.card (Selections I t) = Nat.choose (Fintype.card I) t := by
    change Fintype.card ↥((univ : Finset I).powersetCard t) = _
    rw [Fintype.card_coe, card_powersetCard, card_univ]
  have hh := covers_choose hf
  rw [hsize] at hh
  exact hh.enlarge (fun _ h => h) (fun _ h => count_ge h) le_rfl hd

#print axioms covers_select

end Family
end LocalDeletion
end

/-!
# Success and supersession witnesses

Selecting a proposal from a list and finding it successful costs at most
exp(2τ)R when the sum of its success probabilities is at most R. Restriction
to a specified proposal can use a factor of its own rate over R. A second
success at a fixed different site adds its individual multiplicative cost.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion

variable {V : Type} [Fintype V] [DecidableEq V]

theorem Event.success_upper (T : Trial V) (v : V) :
    (Event.success v).charge T ≤ Real.exp (2 * T.τ) * T.r v := by
  rw [Event.success_charge, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_monotone ?_) (T.valid v).1
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) T.nonneg) (T.valid v).2

namespace Family

/-- One witness for each proposal in S. -/
def any (S : Finset V) : Family V where
  Key := ↥S
  event j := Event.success j.val

variable {T : Trial V} {S : Finset V} {R : ℝ} {d : V → ℝ}

theorem any_total (hs : (∑ v ∈ S, T.r v) ≤ R) :
    (any S).total T ≤ Real.exp (2 * T.τ) * R := by
  calc
    _ = ∑ v ∈ S, (Event.success v).charge T := by
      exact sum_attach S (fun v => (Event.success v).charge T)
    _ ≤ ∑ v ∈ S, Real.exp (2 * T.τ) * T.r v :=
      sum_le_sum fun _ _ => Event.success_upper T _
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

theorem any_load (v : V) :
    (any S).load T v = if v ∈ S then (Event.success v).charge T else 0 := by
  calc
    _ = ∑ w ∈ S, if v = w then (Event.success w).charge T else 0 := by
      simp only [load, any, Event.success, mem_singleton]
      exact sum_attach S (fun w => if v = w then (Event.success w).charge T else 0)
    _ = _ := by simp

theorem covers_any (hs : (∑ v ∈ S, T.r v) ≤ R)
    (hd : ∀ v, 0 ≤ d v) (hr : ∀ v ∈ S, T.r v ≤ d v * R) :
    (any S).Covers T (fun v => v ∈ S) (fun x => ∃ v ∈ S, x v = true)
      (Real.exp (2 * T.τ) * R) d := by
  have hR : 0 ≤ R := (sum_nonneg fun v _ => (T.valid v).1).trans hs
  refine ⟨fun j => singleton_nonempty _, ?_, ?_, any_total hs, ?_⟩
  · intro j v hv
    have he : v = j.val := mem_singleton.mp hv
    exact he.symm ▸ j.property
  · rintro x ⟨v,hv,hx⟩
    exact ⟨⟨v,hv⟩, (Event.success_iff v x).mpr hx⟩
  · intro v
    rw [any_load]
    split
    next hv =>
      refine (Event.success_upper T v).trans ?_
      rw [mul_left_comm (d v)]
      exact mul_le_mul_of_nonneg_left (hr v hv) (Real.exp_pos _).le
    next =>
      exact mul_nonneg (hd v) (mul_nonneg (Real.exp_pos _).le hR)

/-- Append one required success at site u to every witness. -/
def pin (C : Family V) (u : V) : Family V where
  Key := C.Key
  event j := Event.together (fun b : Bool => if b then Event.success u else C.event j) univ

variable {u : V} {C : Family V} {U : V → Prop} {P : (V → Bool) → Prop} {B : ℝ}

theorem pin_support (u : V) (j : C.Key) (v : V) :
    v ∈ ((C.pin u).event j).support ↔ v = u ∨ v ∈ (C.event j).support := by
  simp [pin,Event.mem_support,Event.success,or_comm]

theorem pin_charge (h : C.Covers T U P B d) (hu : ¬ U u) (j : C.Key) :
    ((C.pin u).event j).charge T = (Event.success u).charge T * (C.event j).charge T := by
  let e := fun b : Bool => if b then Event.success u else C.event j
  have hd : Disjoint (Event.success u).support (C.event j).support := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    have he : v = u := mem_singleton.mp hv
    exact hu (he ▸ h.pool j v hm)
  have hh : (↑(univ : Finset Bool) : Set Bool).PairwiseDisjoint fun i => (e i).support := by
    intro i _ k _ hk
    cases i <;> cases k
    · exact False.elim (hk rfl)
    · exact hd.symm
    · exact hd
    · exact False.elim (hk rfl)
  exact (Event.charge_together T e univ hh).trans (Fintype.prod_bool _)

theorem pin_total (h : C.Covers T U P B d) (hu : ¬ U u) :
    (C.pin u).total T ≤ (Real.exp (2 * T.τ) * T.r u) * B := by
  calc
    _ = ∑ j, (Event.success u).charge T * (C.event j).charge T :=
      sum_congr rfl fun j _ => pin_charge h hu j
    _ = (Event.success u).charge T * C.total T := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul (Event.success_upper T u) h.budget (C.total_nonneg T)
      (mul_nonneg (Real.exp_pos _).le (T.valid u).1)

theorem covers_pin (h : C.Covers T U P B d) (hu : ¬ U u)
    (h1 : 1 ≤ d u) :
    (C.pin u).Covers T (fun v => v = u ∨ U v) (fun x => x u = true ∧ P x)
      ((Real.exp (2 * T.τ) * T.r u) * B) d := by
  refine ⟨?_, ?_, ?_, pin_total h hu, ?_⟩
  · intro j
    exact ⟨u,(pin_support (C := C) u j u).mpr (Or.inl rfl)⟩
  · intro j v hv
    exact ((pin_support (C := C) u j v).mp hv).imp_right (h.pool j v)
  · rintro x ⟨hx,hp⟩
    obtain ⟨j, hj⟩ := h.detects x hp
    refine ⟨j,Event.mem_together.mpr ?_⟩
    intro b _
    cases b
    · exact hj
    · exact (Event.success_iff u x).mpr hx
  · intro v
    by_cases he : v = u
    · subst v
      have hB := pin_total h hu
      exact ((C.pin u).load_le_total T u).trans (hB.trans
        (le_mul_of_one_le_left (((C.pin u).total_nonneg T).trans hB) h1))
    · calc
        _ = (Event.success u).charge T * C.load T v := by
          rw [load,load,mul_sum]
          refine sum_congr rfl fun j _ => ?_
          simp only [pin_support (C := C) u j v, pin_charge h hu j, he, false_or, mul_ite, mul_zero]
        _ ≤ (Real.exp (2 * T.τ) * T.r u) * (d v * B) :=
          mul_le_mul (Event.success_upper T u) (h.site v) (C.load_nonneg T v)
            (mul_nonneg (Real.exp_pos _).le (T.valid u).1)
        _ = _ := mul_left_comm _ _ _

#print axioms covers_any
#print axioms covers_pin

end Family
end LocalDeletion
end
