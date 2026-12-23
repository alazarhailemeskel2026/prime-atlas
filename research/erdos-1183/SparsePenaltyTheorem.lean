import SparsePenaltyRelease
import SparsePenaltyThinning

/-!
# Sparse sampling with arbitrary site probabilities

This module completes the implication from the dyadic width estimate
to the linear expectation theorem. On Y, the objective is the greatest
size of a positive integral weighted ideal lattice with translated
ranks in Y, allowing zero. The law used for expected p A draws sites
of A independently with probabilities p and does not read p off A.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset
open PilotTransfer (Profile)
open scoped Classical

/-- Section 5, with both constants independent of the carrier. -/
def SparseConclusion : Prop :=
  ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧
    ∀ (A : Finset ℤ) (p : Profile), (∀ x ∈ A, 0 ≤ p x ∧ p x ≤ q) →
      expected p A ≤ C * ∑ x ∈ A, p x

theorem of_width_input {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hi : WidthInput r) :
    SparseConclusion := by
  let q := min r (rho ^ 200)
  have hq : 0 < q := lt_min hr (pow_pos rho_pos _)
  have hs : Sparse (fun _ => q) := fun _ => ⟨hq.le, min_le_right _ _⟩
  obtain ⟨j₀, hw⟩ := width_law hi hs (fun _ => min_le_left _ _)
  refine ⟨q, linearCost j₀ / q, hq, (min_le_left _ _).trans_lt hr',
    div_pos (linearCost_pos _) hq, ?_⟩
  intro A p hp
  rw [← expected_signal p (Subset.rfl : A ⊆ A)]
  refine Thinning.transfer A (unrestricted A).signal hq p hp ?_
  intro U hu
  rw [expected_signal _ hu]
  exact linear_mean hs hw U

#print axioms maximum_spec
#print axioms of_width_input
end SparsePenalty
