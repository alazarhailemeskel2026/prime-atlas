import GeoLabelGrowth
import Mathlib.Algebra.Order.Ring.Pow

/-!
# A common envelope for all relevant geometric indices

For the four-position estimate we can count geometric observations
even through m². An elementary power bound gives fewer than
⌈m^(1/8)⌉+1 possible exponents j, both for floor((6/5)^j) and 2^j.
The same number bounds D+1 at each retained index. This coarser
estimate is enough for the joint m^(1/4) log m cost in Section 13.
-/

set_option autoImplicit false

namespace GeoLabel

open Real Filter Finset

noncomputable section

def cap (m : ℕ) : ℕ := ⌈(m:ℝ)^(0.125:ℝ)⌉₊ + 1

theorem cap_pos (m : ℕ) : 0 < cap m := Nat.succ_pos _

theorem cap_le {m : ℕ} (hm : 1 ≤ m) : (cap m:ℝ) ≤ 3 * (m:ℝ)^(0.125:ℝ) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := one_le_rpow hm' (by norm_num : (0:ℝ) ≤ 0.125)
  have hs := Nat.ceil_lt_add_one (zero_le_one.trans hp)
  unfold cap
  push_cast
  linarith

theorem cap_sq {m : ℕ} (hm : 1 ≤ m) : ((cap m:ℝ))^2 ≤ 9 * (m:ℝ)^(0.25:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (cap_le hm) 2).trans
  rw [mul_pow, sq ((m:ℝ)^(0.125:ℝ)), ← rpow_add hp, show (0.125:ℝ)+0.125 = 0.25 by norm_num]
  norm_num

theorem dim_cap {m ℓ : ℕ} (hm : 1 ≤ m) (h : ℓ ≤ m^2) : dim ℓ + 1 ≤ cap m := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply Nat.add_le_add_right _ 1
  apply Nat.ceil_mono
  calc
    (ℓ:ℝ)^(0.005:ℝ) ≤ ((m:ℝ)^2)^(0.005:ℝ) :=
      rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)
    _ ≤ (m:ℝ)^(0.125:ℝ) := by
      rw [← rpow_natCast_mul (by positivity : (0:ℝ) ≤ m)]
      exact rpow_le_rpow_of_exponent_le hm' (by norm_num)

private def ratio : ℝ := (6/5:ℝ)^(0.05:ℝ)

private theorem ratio_gt : 1 < ratio :=
  one_lt_rpow (by norm_num) (by norm_num)

private theorem ratio_pow {m j : ℕ} (hm : 1 ≤ m) (hj : index j ≤ m^2) :
    ratio^j ≤ 2 * (m:ℝ)^(0.1:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : (6/5:ℝ)^j ≤ 2 * (m:ℝ)^2 := by
    have h₁ : (6/5:ℝ)^j < (index j:ℝ)+1 := Nat.lt_floor_add_one _
    have h₂ : (index j:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hj
    linarith only [h₁, h₂, one_le_pow₀ hm' (n:=2)]
  have he : ratio^j = ((6/5:ℝ)^j)^(0.05:ℝ) := by
    unfold ratio
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6/5),
      ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 6/5), mul_comm]
  rw [he]
  apply (rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 0.05)).trans
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
    ← rpow_natCast_mul (by positivity : (0:ℝ) ≤ m),
    show ((2:ℕ):ℝ) * 0.05 = 0.1 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (0.05:ℝ) ≤ 1)).trans_eq (rpow_one _)

/-- The common cutoff for geometric and dyadic exponents. -/
def Covers (m : ℕ) : Prop := ∀ j, index j ≤ m^2 → j < cap m

theorem eventually_covers : ∀ᶠ m : ℕ in atTop, Covers m := by
  have hp := sub_pos.mpr ratio_gt
  have ht : Tendsto (fun m : ℕ => (m:ℝ)^(0.025:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.025)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (eventually_ge_atTop (2/(ratio-1)))] with m hm ht'
  intro j hj
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hb := one_add_mul_sub_le_pow (a:=ratio) (by linarith only [ratio_gt]) j
  have hq := ratio_pow hm hj
  have h₁ : 2 * (m:ℝ)^(0.1:ℝ) ≤ (m:ℝ)^(0.125:ℝ) * (ratio-1) := by
    have hv := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp ht')
      (rpow_nonneg hm'.le (0.1:ℝ))
    rw [← mul_assoc, ← rpow_add hm', show (0.1:ℝ)+0.025 = 0.125 by norm_num] at hv
    rwa [mul_comm ((m:ℝ)^(0.1:ℝ)) 2] at hv
  have hj' : (j:ℝ) ≤ (m:ℝ)^(0.125:ℝ) :=
    le_of_mul_le_mul_right (by linarith only [hb, hq, h₁]) hp
  exact Nat.lt_succ_of_le (Nat.cast_le.mp (hj'.trans (Nat.le_ceil _)))

theorem Covers.dyadic {m j : ℕ} (h : Covers m) (hj : 2^j ≤ m^2) : j < cap m := by
  have he : index j ≤ 2^j := by
    apply Nat.floor_le_of_le
    push_cast
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact h j (he.trans hj)

/-- The loose cutoff m² contains m^1.001, including equality. -/
theorem visible_sq {m ℓ : ℕ} (hm : 1 ≤ m)
    (h : (ℓ:ℝ) ≤ (m:ℝ)^(1.001:ℝ)) : ℓ ≤ m^2 := by
  have h' : (ℓ:ℝ) ≤ (m:ℝ)^2 := by
    rw [← rpow_natCast]
    exact h.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by norm_num))
  exact_mod_cast h'

#print axioms cap_sq
#print axioms dim_cap
#print axioms eventually_covers
#print axioms Covers.dyadic

end
end GeoLabel
