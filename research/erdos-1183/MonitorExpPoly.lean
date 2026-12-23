import MonitorExp

/-!
# Absorbing the number of precursor branches

At a fixed anchor the explicit extension loss is 2^20 (m+1)^26.
This estimate is uniform in the cubic modulus and the stage.
-/

set_option autoImplicit false
open Filter Real
noncomputable section
namespace MonitorExp

theorem precursor : ∀ᶠ m : ℕ in atTop,
    (((2^20 * (m+1)^26):ℕ):ℝ) ≤ (2:ℝ) ^ r m := by
  obtain ⟨N,hN⟩ := StageRaw.eventually_decay 26 (by norm_num : (0:ℝ)<0.975)
    zero_lt_one (by positivity : (0:ℝ)<1/2^46)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with m hn hm
  have h := hN m hn
  rw [one_mul,rpow_neg (by norm_num : (0:ℝ)≤2),← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h
  refine le_trans ?_ h
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h₁ : (m:ℝ) + 1 ≤ 2 * (m:ℝ) := by linarith only [hm']
  calc
    (2:ℝ)^20 * ((m:ℝ)+1)^26 ≤ (2:ℝ)^20 * (2*(m:ℝ))^26 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 26)
        (by positivity)
    _ = (m:ℝ)^26 * (2:ℝ)^46 := by ring

#print axioms precursor
end MonitorExp
