import MaskBandPotential
import Mathlib.Data.Real.Sqrt

/-!
# Choosing a common relative cutoff

For any positive κ one can fix a dyadic reciprocal d > 2 satisfying
both the square-root estimate in the light test and the original
inequality for δ = 1/d. No candidate or level enters the choice.
Beyond an explicit scale, every persistent step D with g ≤ d D
at a high band is in the large-step range D ≥ L^.06.
-/

set_option autoImplicit false
noncomputable section

namespace MaskInduction.Band

variable {κ : ℝ} {d k j D a : ℕ}

theorem cutoff_exists (hκ : 0 < κ) :
    ∃ d : ℕ, 2 < d ∧ (∃ a : ℕ, d = 2^a) ∧ 800 ≤ κ * Real.sqrt d ∧
      200 * Real.sqrt (1/(d:ℝ)) / (Real.sqrt 2 - 1) < κ := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (2:ℝ) ((800 / κ)^2))
  let d : ℕ := 2^a
  have hd : (a:ℝ) < d := by exact_mod_cast (show a < d from Nat.lt_two_pow_self)
  have hd₂ : (2:ℝ) < d := ((le_max_left _ _).trans_lt ha).trans hd
  have hpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith only [hd₂])
  have hcut : 800 ≤ κ * Real.sqrt d := by
    rw [mul_comm, ← div_le_iff₀ hκ]
    exact Real.le_sqrt_of_sq_le (((le_max_right _ _).trans_lt ha).trans hd).le
  refine ⟨d,by exact_mod_cast hd₂,⟨a,rfl⟩,hcut,?_⟩
  have h₂ : 4/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hg := mul_le_mul_of_nonneg_left h₂ (mul_pos hκ hpos).le
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one,← mul_div_assoc,mul_one,
    div_lt_iff₀ (by linarith only [h₂]),div_lt_iff₀ hpos]
  linarith only [hg,hcut]

theorem cutoff_fit (hd : d ≤ 2^a) (hk : 2*a ≤ k) :
    (d:ℝ) ≤ ((2^k:ℕ):ℝ)^(0.9:ℝ) := by
  have h : (d:ℝ) ≤ (2:ℝ)^a := by exact_mod_cast hd
  have hk' : 2 * (a:ℝ) ≤ k := by exact_mod_cast hk
  refine h.trans ?_
  rw [dyadic,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hk',Nat.cast_nonneg (α := ℝ) k]

theorem large_step (hcut : (d:ℝ) ≤ ((2^k:ℕ):ℝ)^(0.9:ℝ))
    (hhigh : ((2^k:ℕ):ℝ)^(0.96:ℝ) ≤ (2:ℝ)^j) (hstep : 2^j ≤ d * D) :
    ((2^k:ℕ):ℝ)^(0.06:ℝ) ≤ D := by
  let L := ((2^k:ℕ):ℝ)
  have hp : 0 < L := by unfold L; positivity
  have hs : (2:ℝ)^j ≤ (d:ℝ) * D := by exact_mod_cast hstep
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (0.9:ℝ))
  change L^(0.9:ℝ) * L^(0.06:ℝ) ≤ L^(0.9:ℝ) * D
  rw [← Real.rpow_add hp,show (0.9:ℝ) + 0.06 = 0.96 by norm_num]
  exact hhigh.trans (hs.trans (mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg D)))

#print axioms cutoff_exists
#print axioms cutoff_fit
#print axioms large_step
end MaskInduction.Band
