import MaskInductionSavings

/-!
# Size of masks at retained dyadic scales

The cutoff depends only on the lower probability parameter.
The summable envelope is the same one used for mask packing. The
cardinality estimate applies with either the progression cost or the
unrestricted decay.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction Filter
open scoped Classical
noncomputable section
namespace LongProgression

def SmallMasks (θ : Params) (j₀ : ℕ) : Prop :=
  ∀ j ≥ j₀, ∀ s : ℕ, ((2^j:ℕ):ℝ)^(-0.001:ℝ) ≤ decay (sigma θ) s →
    (s:ℝ) ≤ ((2^j:ℕ):ℝ)^(0.0005:ℝ)

theorem small_masks (θ : Params) : ∃ j₀ : ℕ, SmallMasks θ j₀ := by
  have ht := (envelope_summable (by norm_num : (0:ℝ) < 0.0005)).tendsto_atTop_zero
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (sigma_pos θ)))
  refine ⟨j₀,?_⟩
  intro j hj s hs
  have h := h₀ j hj
  have h₁ : sigma θ * s ≤ 0.001 * (j:ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),decay] at hs
    have h' := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hs
    linarith only [h']
  have h₂ : sigma θ * s ≤ ((j:ℝ)+1)^2 := h₁.trans (by
    nlinarith only [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j])
  have h₃ := (mul_le_mul_of_nonneg_right h₂ (decay_pos 0.0005 j).le).trans h.le
  have h₄ : (s:ℝ) * decay 0.0005 j ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ (sigma_pos θ), ← mul_assoc,mul_one]
    exact h₃
  apply (mul_le_mul_iff_left₀ (decay_pos 0.0005 j)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),decay,
    ← Real.rpow_add (by norm_num),show (j:ℝ)*0.0005 + -0.0005*(j:ℝ) = 0 by ring,
    Real.rpow_zero]
  exact h₄

theorem SmallMasks.prog {θ : Params} {j₀ j s k : ℕ} (h : SmallMasks θ j₀) (hj : j₀ ≤ j)
    (hs : ((2^j:ℕ):ℝ)^(-0.001:ℝ) ≤ progCost θ k s) :
    (s:ℝ) ≤ ((2^j:ℕ):ℝ)^(0.0005:ℝ) :=
  h j hj s (hs.trans (prog_simple θ k s))

#print axioms small_masks
#print axioms SmallMasks.prog
end LongProgression
