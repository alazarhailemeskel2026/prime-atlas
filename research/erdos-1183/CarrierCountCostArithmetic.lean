import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt

/-!
# Numerical combination of the two square roots

The mask product contributes w⁴ after taking its square root. If w
is small the spare factor w³ pays for the scale. If the reference
weight F is at least d¹⁰⁰⁰ then a small power of F pays for it instead.
-/

set_option autoImplicit false
namespace CarrierCount
open Real
noncomputable section

variable {A d F w ε ν z p : ℝ}

private theorem sqrt_product (ha : 0 ≤ A) (hd : 1 ≤ d) (hf : 1 ≤ F)
    (hp : p ≤ A * w^8 * d^(8*ε) * F^(0.1:ℝ)) :
    √p ≤ √A * w^4 * d^(4*ε) * F^(0.05:ℝ) := by
  have hd' := zero_lt_one.trans_le hd
  have hf' := zero_lt_one.trans_le hf
  have he : A * w^8 * d^(8*ε) * F^(0.1:ℝ) =
      (√A * w^4 * d^(4*ε) * F^(0.05:ℝ))^2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt ha, ← pow_mul, ← rpow_mul_natCast hd'.le,
      ← rpow_mul_natCast hf'.le]
    push_cast
    rw [show 4*ε*2 = 8*ε by ring, show (0.05:ℝ)*2 = 0.1 by norm_num]
  exact (sqrt_le_sqrt (hp.trans_eq he)).trans_eq (sqrt_sq (by positivity))

private theorem scale_small (hd : 1 ≤ d) (hw : 0 ≤ w) (hν : ν + 4*ε ≤ 0.003)
    (hs : w ≤ d^(-0.001:ℝ)) : d^(ν + 4*ε) * w^3 ≤ 1 := by
  have hd' := zero_lt_one.trans_le hd
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hs 3)
    (rpow_nonneg hd'.le (ν + 4*ε))).trans ?_
  rw [← rpow_mul_natCast hd'.le, ← rpow_add hd']
  apply rpow_le_one_of_one_le_of_nonpos hd
  push_cast
  linarith

private theorem scale_cost (hd : 1 ≤ d) (hf : 1 ≤ F) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hν : ν + 4*ε ≤ 0.003) (hν' : ν ≤ 1)
    (hcase : w ≤ d^(-0.001:ℝ) ∨ d^1000 ≤ F) :
    d^(ν + 4*ε) * w^3 * F^(0.05 + ν/1000) ≤ F := by
  have hd' := zero_lt_one.trans_le hd
  have hf' := zero_lt_one.trans_le hf
  have hb : d^(ν + 4*ε) * w^3 ≤ F^(0.001:ℝ) := by
    rcases hcase with hs | hF
    · exact (scale_small hd hw hν hs).trans (one_le_rpow hf (by norm_num))
    · have hm : d ≤ F^(0.001:ℝ) := by
        have h := rpow_le_rpow (by positivity) hF (by norm_num : (0:ℝ) ≤ 0.001)
        rw [← rpow_natCast_mul hd'.le,show ((1000:ℕ):ℝ) * 0.001 = 1 by norm_num,rpow_one] at h
        exact h
      have ht : d^(ν + 4*ε) ≤ d :=
        (rpow_le_rpow_of_exponent_le hd (by linarith : ν + 4*ε ≤ 1)).trans_eq (rpow_one _)
      exact (mul_le_of_le_one_right (rpow_nonneg hd'.le _)
        (pow_le_one₀ hw hw')).trans (ht.trans hm)
  refine (mul_le_mul_of_nonneg_right hb (rpow_nonneg hf'.le _)).trans ?_
  rw [← rpow_add hf']
  exact (rpow_le_rpow_of_exponent_le hf
    (by linarith : (0.001:ℝ) + (0.05 + ν/1000) ≤ 1)).trans_eq (rpow_one _)

/-- A per-site bound using the square-root moment and the inclusion
probability at that site. The clean case takes F=1. -/
theorem site_cost (ha : 0 ≤ A) (hd : 1 ≤ d) (hf : 1 ≤ F) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hν : ν + 4*ε ≤ 0.003) (hν' : ν ≤ 1)
    (hcase : w ≤ d^(-0.001:ℝ) ∨ d^1000 ≤ F)
    (hz : z ≤ 12 * d^ν * F^(ν/1000)) (hp : p ≤ A * w^8 * d^(8*ε) * F^(0.1:ℝ)) :
    z * √p ≤ 12 * √A * w * F := by
  have hd' := zero_lt_one.trans_le hd
  have hf' := zero_lt_one.trans_le hf
  refine (mul_le_mul hz (sqrt_product ha hd hf hp) (sqrt_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_cost hd hf hw hw' hν hν' hcase)
    (by positivity : 0 ≤ 12 * √A * w))
  rw [rpow_add hd', rpow_add hf']
  exact le_of_eq (by ring)

end
end CarrierCount

#print axioms CarrierCount.site_cost