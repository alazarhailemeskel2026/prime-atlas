import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Parameter comparisons between two scales

The variable X denotes the thousandth root of the parent carrier size,
and y the corresponding root for a child of size r. The finite
inequalities here implement the comparisons on X^60 ≤ r ≤ X^400.
No rounding of either real root is used.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty

def leading (C X : ℝ) : ℝ := C * (1 - 1 / (2 * X))
def smallerCoeff (C X : ℝ) : ℝ := C * (1 - 3 / (4 * X))
def rho : ℝ := 1 / 16
def scale (n : ℕ) : ℝ := (n : ℝ) ^ ((1000 : ℝ)⁻¹)
def price (n : ℕ) : ℝ := scale n ^ 200

theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_discount : 2 * rho ≤ 1 := by norm_num [rho]
theorem rho_le : rho ≤ 1 := by norm_num [rho]
theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem scale_pow (n : ℕ) : scale n ^ 1000 = (n : ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

variable {X C : ℝ} {n r : ℕ}

theorem scale_one (hn : 0 < n) : 1 ≤ scale n := by
  apply le_of_pow_le_pow_left₀ (by decide : (1000 : ℕ) ≠ 0) (scale_nonneg n)
  rw [one_pow, scale_pow]
  exact_mod_cast (Nat.succ_le_of_lt hn)

theorem scale_pos (hn : 0 < n) : 0 < scale n := zero_lt_one.trans_le (scale_one hn)

theorem scale_mono : Monotone scale := by
  intro n m h
  apply le_of_pow_le_pow_left₀ (by decide : (1000 : ℕ) ≠ 0) (scale_nonneg m)
  rw [scale_pow, scale_pow]
  exact Nat.cast_le.mpr h

theorem price_nonneg (n : ℕ) : 0 ≤ price n := pow_nonneg (scale_nonneg _) _

theorem leading_nonneg (hc : 0 ≤ C) (hx : 1 ≤ X) : 0 ≤ leading C X := by
  have hx' : 0 < X := zero_lt_one.trans_le hx
  have hb : 1 / (2 * X) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact mul_nonneg hc (sub_nonneg.mpr hb)

theorem leading_le (hc : 0 ≤ C) (hx : 0 ≤ X) : leading C X ≤ C :=
  mul_le_of_le_one_right hc (sub_le_self _ (by positivity))

structure Near (X : ℝ) (r : ℕ) : Prop where
  large : 16 ≤ X
  lo : X^60 ≤ (r : ℝ)
  hi : (r : ℝ) ≤ X^400

namespace Near

variable (h : Near X r)
include h

theorem one : 1 ≤ X := (show (1 : ℝ) ≤ 16 by norm_num).trans h.large
theorem pos : 0 < X := zero_lt_one.trans_le h.one
theorem nonempty : 0 < r := Nat.cast_pos.mp ((pow_pos h.pos _).trans_le h.lo)
theorem child : 1 ≤ scale r := scale_one h.nonempty

theorem child_le : scale r ≤ X := by
  apply le_of_pow_le_pow_left₀ (by decide : (1000 : ℕ) ≠ 0) h.pos.le
  rw [scale_pow]
  exact h.hi.trans (pow_le_pow_right₀ h.one (by decide))

theorem smaller (he : X = scale n) : r < n := by
  have hx : 1 < X := (show (1 : ℝ) < 16 by norm_num).trans_le h.large
  have h₁ : (r : ℝ) < X ^ 1000 := h.hi.trans_lt (pow_lt_pow_right₀ hx (by decide))
  rw [he, scale_pow] at h₁
  exact Nat.cast_lt.mp h₁

theorem price_le : price r ≤ X^80 := by
  apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (pow_nonneg h.pos.le _)
  rw [price, ← pow_mul, ← pow_mul]
  change scale r ^ 1000 ≤ X ^ 400
  rw [scale_pow]
  exact h.hi

theorem width_le {d : ℕ} (hd : (d : ℝ)^20 ≤ X) : (d : ℝ) ≤ scale r := by
  apply le_of_pow_le_pow_left₀ (by decide : (1000 : ℕ) ≠ 0) (scale_nonneg _)
  rw [scale_pow]
  calc
    _ = ((d : ℝ)^20)^50 := by rw [← pow_mul]
    _ ≤ X^50 := pow_le_pow_left₀ (by positivity) hd _
    _ ≤ X^60 := pow_le_pow_right₀ h.one (by decide)
    _ ≤ _ := h.lo

theorem coefficient (hc : 0 ≤ C) : leading C (scale r) ≤ smallerCoeff C X := by
  have hy := scale_pos h.nonempty
  have hx := h.pos
  have hsq : (scale r)^2 ≤ X := by
    apply le_of_pow_le_pow_left₀ (by decide : (500 : ℕ) ≠ 0) hx.le
    rw [← pow_mul]
    change scale r ^ 1000 ≤ X ^ 500
    rw [scale_pow]
    exact h.hi.trans (pow_le_pow_right₀ h.one (by decide))
  have h₁ : 3 * scale r ≤ 2 * X := by
    nlinarith [h.large, sq_nonneg (scale r - 2)]
  have h₂ : 3 / (4 * X) ≤ 1 / (2 * scale r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₁]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ _) hc

theorem lower_power : X^6 ≤ scale r ^ 100 := by
  apply le_of_pow_le_pow_left₀ (by decide : (10 : ℕ) ≠ 0) (pow_nonneg (scale_nonneg _) _)
  rw [← pow_mul, ← pow_mul]
  change X^60 ≤ scale r ^ 1000
  rw [scale_pow]
  exact h.lo

theorem error (hc : 0 ≤ C) : 2 * (C * scale r ^ 900) ≤ 2 * C / X^6 * r := by
  have hx := h.pos
  have hy := scale_nonneg r
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hx _)]
  calc
    _ ≤ 2 * (C * scale r ^ 900) * scale r ^ 100 :=
      mul_le_mul_of_nonneg_left h.lower_power (by positivity)
    _ = 2 * C * scale r ^ 1000 := by ring
    _ = _ := by rw [scale_pow]

end Near

#print axioms scale_pow
#print axioms Near.smaller
#print axioms Near.price_le
#print axioms Near.width_le
#print axioms Near.coefficient
#print axioms Near.error
end SparsePenalty
