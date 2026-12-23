import MonitorExpDefs

/-!
# Aggregating mixed four-site bounds

The four-site multiplicity within a single class can itself have
exponent 0.30. The family count at exponent 0.28 still fits into
the natural exponential allowed by the stage estimate.
-/

set_option autoImplicit false
open Real
noncomputable section
namespace MonitorExp

theorem four_large {C : ℝ} {m : ℕ} (hC : 1 ≤ C) (hm : 1 ≤ m) :
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) * (2:ℝ) ^ (C * (m:ℝ) ^ (0.30:ℝ)) +
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.30:ℝ)) ≤ exp ((4*C) * (m:ℝ) ^ (0.30:ℝ)) := by
  let u := C * (m:ℝ) ^ (0.30:ℝ)
  let v := C * (m:ℝ) ^ (0.28:ℝ)
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu : 1 ≤ u := one_le_mul_of_one_le_of_one_le hC (one_le_rpow hh (by norm_num))
  have huv : v ≤ u := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hh (by norm_num)) (by linarith)
  have h2 : 1 ≤ (2:ℝ)^u := one_le_rpow (by norm_num) (by linarith)
  have h3 := le_mul_of_one_le_right (zero_le_one.trans h2) h2
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (2:ℝ)^u * (2:ℝ)^u + (2:ℝ)^u :=
      add_le_add (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_exponent_le (by norm_num) huv) (by positivity)) le_rfl
    _ ≤ (2:ℝ) * ((2:ℝ) ^ u * (2:ℝ) ^ u) := by
      linarith only [h3]
    _ = (2:ℝ) ^ ((1:ℝ) + (u + u)) := by rw [rpow_add (by norm_num),rpow_one,rpow_add (by norm_num)]
    _ ≤ _ := by
      rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp,mul_assoc (4:ℝ)]
      change _ ≤ 4 * u
      refine (mul_le_of_le_one_left (by linarith : 0 ≤ (1:ℝ) + (u+u)) hl).trans ?_
      linarith

#print axioms four_large
end MonitorExp
