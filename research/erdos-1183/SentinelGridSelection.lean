import SentinelGridEvents
import SentinelGridBudget

/-!
# Simultaneous choice of the auxiliary frequencies

The local lemma uses the unconditional count of exceptional draws
and the charge paid by each individual grid coordinate. The finite
family may contain many different scales with overlapping supports.
The selected draw works before any window or list of classes is fixed.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset PredictableSigns
open scoped Classical

variable {V : Type} [DecidableEq V] {q : V → ℕ} {F : Finset (Test V)}

def Sparse (F : Finset (Test V)) : Prop :=
  ∀ v m, ((F.filter (fun T => v ∈ T.sites)).filter (fun T => T.m = m)).card ≤ 2^(m/1000)

def Test.cost (T : Test V) : ℝ := decay (T.m/32)

theorem Sparse.budget (hf : Sparse F) (hv : ∀ T ∈ F, T.Valid q) (v : V) :
    (∑ T ∈ F with v ∈ T.sites, T.cost) ≤ 1/2 :=
  site_budget _ Test.m (fun T hT => (hv T (mem_filter.mp hT).1).large) (hf v)

theorem Sparse.criterion (hf : Sparse F) (hv : ∀ T ∈ F, T.Valid q) :
    (∀ T ∈ F, 0 ≤ T.cost ∧ T.cost ≤ 1/2) ∧
    (∀ T ∈ F, decay (T.m/20) ≤
      T.cost * ∏ B ∈ neighbors F Test.sites T, (1 - B.cost)) := by
  refine LocalDeletion.activity_criterion (F := F) (S := Test.sites) (c := Test.cost)
    (mass := fun T => decay (T.m/20)) (b := fun _ => 1/2)
    (fun _ _ => (decay_pos _).le) (fun T hT => (hv T hT).nonempty)
    (fun _ => le_rfl) ?_ (hf.budget hv)
  intro T hT
  rw [sum_const,nsmul_eq_mul,show 2 * ((T.sites.card:ℝ) * (1/2)) = T.sites.card by ring]
  exact activity_decay (hv T hT).large (hv T hT).few

variable [Fintype V]

def Good (F : Finset (Test V)) (X : Draw q) :=
  ∀ T ∈ F, (T.differences q X).card ≤ T.cap

theorem Test.Valid.mass {T : Test V} (h : T.Valid q) :
    ((T.bad q).card : ℝ) ≤ decay (T.m/20) * Fintype.card (Draw q) := by
  rw [decay,mul_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast Test.bad_count h

theorem Sparse.charges (hf : Sparse F) (hv : ∀ T ∈ F, T.Valid q) :
    Charges (fun T => T.bad q) F Test.cost := by
  obtain ⟨hc,hb⟩ := hf.criterion hv
  apply (Test.localized F q).charges (fun T hT =>
    ⟨(hc T hT).1, (hc T hT).2.trans (by norm_num)⟩)
  intro T hT
  exact (hv T hT).mass.trans (mul_le_mul_of_nonneg_right (hb T hT) (Nat.cast_nonneg _))

theorem simultaneous (hf : Sparse F) (hv : ∀ T ∈ F, T.Valid q) :
    ∃ X : Draw q, Good F X := by
  have hc := (hf.criterion hv).1
  obtain ⟨X,hX⟩ := (hf.charges hv).nonempty (fun T hT =>
    lt_of_le_of_lt (hc T hT).2 (by norm_num))
  refine ⟨X,fun T hT => le_of_not_gt ?_⟩
  exact fun h => mem_avoid.mp hX T hT (Test.mem_bad.mpr h)

#print axioms Sparse.budget
#print axioms Sparse.criterion
#print axioms Sparse.charges
#print axioms simultaneous

end SentinelGrid
