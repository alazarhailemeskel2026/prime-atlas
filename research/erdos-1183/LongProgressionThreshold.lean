import LongProgressionBound
import LongProgressionCard

/-!
# A single lower cutoff on the progression length

The cutoff depends only on the pilot bounds θ. It enforces
the hypotheses of the giant-weight gain, the comparisons used in
grouped packing and the contraction for the recursive contribution.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction Filter
open scoped Classical
noncomputable section
namespace LongProgression

structure Ready (θ : Params) (K : ℕ) : Prop where
  large : 2 ≤ K
  contract : Contract θ K
  giant : ∃ M, M ≤ K ∧ GiantAt θ M K

theorem Ready.mono {θ : Params} {K L : ℕ}
    (h : Ready θ K) (he : K ≤ L) : Ready θ L := by
  obtain ⟨M,hm,hg⟩ := h.giant
  exact ⟨h.large.trans he, fun k hk => h.contract k (he.trans hk),
    M,hm.trans he,hg.mono he⟩

theorem ready (θ : Params) : ∀ᶠ K : ℕ in atTop, Ready θ K := by
  obtain ⟨M,hm⟩ := exists_nat_gt (32 / rho θ)
  have hM : 32 ≤ rho θ*M := by
    rw [mul_comm]
    exact (div_le_iff₀ (rho_pos θ)).mp hm.le
  obtain ⟨K₁,h₁⟩ := SumsetModerate.giant θ M hM
  obtain ⟨K₂,h₂⟩ := contract θ
  refine eventually_atTop.mpr ⟨max (max 2 M) (max K₁ K₂),?_⟩
  intro K hK
  refine ⟨by omega, fun k hk => h₂ k (by omega),M,by omega,?_⟩
  intro F T a k d L hk ht hl hs hz hp
  apply wins_of_giant (by omega) ht
  exact h₁ T F.H a F.anchor k F.l d F.d L (by omega) ht F.run F.longest hl hs hz hp

#print axioms Ready.mono
#print axioms ready
end LongProgression
