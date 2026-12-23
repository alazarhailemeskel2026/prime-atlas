import SparsePenaltyTheorem
import CarrierCount

/-!
# Sparse independent sampling on arbitrary integer ranks

For a finite retained set Y, maximum_spec characterizes maximum Y as
the greatest of 0 and all sizes of fitted translated weighted ideal
lattices. The result here is the linear expectation theorem of Section
5. It has no width or regularity assumption on the integer carrier.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset
open PilotTransfer (Profile siteMass siteMean)
open scoped Classical

theorem sparse_sampling :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ (A : Finset ℤ) (p : Profile), (∀ x ∈ A, 0 ≤ p x ∧ p x ≤ q) →
        (∑ Y ∈ A.powerset, siteMass p A Y * maximum Y) ≤ C * ∑ x ∈ A, p x := by
  obtain ⟨r, hr, hr', hi⟩ := CarrierCount.sparse_site (δ := (1/40000 : ℝ))
    (by norm_num) (by norm_num)
  exact of_width_input hr hr' hi

/-- The same estimate in the sign-function formulation. -/
theorem sparse_site_mean :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ (A : Finset ℤ) (p : Profile), (∀ x ∈ A, 0 ≤ p x ∧ p x ≤ q) →
        siteMean p A (fun w => maximum (A.filter fun z => w z = true)) ≤
          C * ∑ x ∈ A, p x := by
  obtain ⟨q, C, hq, hq', hc, h⟩ := sparse_sampling
  refine ⟨q, C, hq, hq', hc, ?_⟩
  intro A p hp
  rw [expected_filter]
  exact h A p hp

#print axioms maximum_spec
#print axioms penalty_mean
#print axioms sparse_sampling
#print axioms sparse_site_mean
end SparsePenalty
