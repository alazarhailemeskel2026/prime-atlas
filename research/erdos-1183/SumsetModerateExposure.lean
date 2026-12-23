import SumsetModerateSeparation
import SparsePenalty

/-!
# The exposure lemma for progression masks

The independent sparse sampling theorem applies to the retained
starts after the unselected translates have been exposed. Its
objective agrees exactly with the original weighted ideal maximum.
This gives the isolated estimate and then the separated estimate
with a common constant, independent of the profile, mask and window.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace SumsetModerate

theorem exposure (θ : Params) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 < K ∧ K ≤ N ∧ 0 < C ∧
      IsolatedEstimate θ K C ∧ SeparatedEstimate θ N C := by
  obtain ⟨q, C, hq, hq', hc, hsp⟩ := SparsePenalty.sparse_sampling
  obtain ⟨K, N, hk, hn, hpq, hcost⟩ := thresholds θ hq hq'
  have his : IsolatedEstimate θ K C := by
    intro P hp b J W S hi hs
    have hsmall (x : ℤ) : 0 ≤ maskProduct P S b x ∧ maskProduct P S b x ≤ q := by
      refine ⟨maskProduct_nonneg hp S b x, (maskProduct_le hp S b x).trans ?_⟩
      exact (pow_le_pow_of_le_one (q_pos θ).le (sub_le_self _ θ.p_pos.le) hs).trans hpq
    have hbound (R : Finset ℤ) (_ : R ⊆ J.points) :
        siteMean (maskProduct P S b) R (fun v => SparsePenalty.maximum (thin R v)) ≤
          C * ∑ x ∈ R, maskProduct P S b x := by
      unfold thin
      rw [SparsePenalty.expected_filter]
      exact hsp R _ (fun x _ => hsmall x)
    have he := hi.bound hp.unit SparsePenalty.maximum hbound
    unfold Window.mean maskMean
    simp_rw [SparsePenalty.maskMax_eq]
    exact he
  exact ⟨K, N, C, hk, hn, hc, his, separated_estimate hk hn hc.le hcost his⟩

/-- An unconditional choice of thresholds for the separated input
of the mask induction, for arbitrary experiment domains. -/
theorem mask_exposed (θ : Params) :
    ∃ N : ℕ, ∃ C : ℝ, ∀ s : Scale, N ≤ s.K → C ≤ s.C →
      ∀ (D : Finset ℤ) (P : Profile), InBounds θ P → ∀ b : Bool, Exposed θ s D P b := by
  obtain ⟨_, N, C, _, _, hc, _, hsep⟩ := exposure θ
  exact ⟨N, C, fun _ hn hC D _ hp b => hsep.exposed hc.le hn hC D hp b⟩

#print axioms exposure
#print axioms mask_exposed
end SumsetModerate
