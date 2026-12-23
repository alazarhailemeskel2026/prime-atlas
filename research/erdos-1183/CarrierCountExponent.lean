import CarrierCountEnumeration
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Explicit uniform exponent for the support count

All counting estimates are in base two. The cardinality bound has constant
5 for carriers with n ≤ 2^X. The exponent per site can be made smaller
than any fixed positive number simultaneously for all carriers, all
allowed factor sizes and all m above X^(26/25).
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter
noncomputable section

/-- Largest allowed short factor size. -/
def factorCut (X : ℕ) := ⌊(X : ℝ)^((1:ℝ)/50)⌋₊

/-- Largest support size exempt from the strict support test. -/
def supportCut (X : ℕ) := ⌊(X : ℝ)^((26:ℝ)/25)⌋₊

variable {X H m : ℕ} {A : Finset ℤ}

theorem factorCut_pos (hX : 1 ≤ X) : 0 < factorCut X := by
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  exact Nat.le_floor (by simpa using one_le_rpow hx (show 0 ≤ (1:ℝ)/50 by norm_num))

theorem factorCut_le (X : ℕ) : (factorCut X : ℝ) ≤ (X : ℝ)^((1:ℝ)/50) :=
  Nat.floor_le (by positivity)

theorem supportCut_lt (hm : supportCut X < m) :
    (X : ℝ)^((26:ℝ)/25) < (m : ℝ) := by
  refine (Nat.lt_floor_add_one _).trans_le ?_
  unfold supportCut at hm
  exact_mod_cast (show ⌊(X:ℝ)^((26:ℝ)/25)⌋₊ + 1 ≤ m from hm)

theorem supportCut_le (X : ℕ) : (supportCut X : ℝ) ≤ (X : ℝ)^((26:ℝ)/25) :=
  Nat.floor_le (by positivity)

private theorem factor_power (hX : 1 ≤ X) (hh : H ≤ factorCut X) :
    ((5 * X * H : ℕ) : ℝ) ≤ 5 * (X : ℝ)^((51:ℝ)/50) := by
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have h : (H : ℝ) ≤ (X : ℝ)^((1:ℝ)/50) :=
    le_trans (by exact_mod_cast hh) (factorCut_le X)
  push_cast
  rw [show (51:ℝ)/50 = 1 + 1/50 by norm_num, rpow_add (zero_lt_one.trans_le hx),
    rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem entry_bound (hX : 1 ≤ X) (hh : H ≤ factorCut X) :
    ((m : ℝ) + 1)^(5 * X * H) ≤ (2 : ℝ)^
      (5 * (X : ℝ)^((51:ℝ)/50) * logb 2 (m+1)) := by
  rw [← logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity), logb_pow]
  exact mul_le_mul_of_nonneg_right (factor_power hX hh)
    (logb_nonneg (by norm_num) (by simp))

/-- Counting supports on a carrier, with an explicit constant. -/
theorem family_card_exp (hX : 1 ≤ X) (hA : A.card ≤ 2^X) (hm : 0 < m) :
    ((family A X (factorCut X) m).card : ℝ) ≤ (2 : ℝ)^
      (5 * (X : ℝ)^((51:ℝ)/50) * logb 2 (m+1)) := by
  refine le_trans ?_ (entry_bound hX (le_refl (factorCut X)))
  exact_mod_cast family_card_pow hA (factorCut_pos hX) hm

private theorem log_two_lower : (1/2 : ℝ) ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

private theorem log_succ_small {y : ℝ} (hy : 1 ≤ y) :
    logb 2 (y+1) ≤ 202 * y^(0.01:ℝ) := by
  have hy' := zero_lt_one.trans_le hy
  have h : log (y+1) ≤ 101 * y^(0.01:ℝ) := by
    have hl := log_le_sub_one_of_pos (rpow_pos_of_pos hy' (0.01:ℝ))
    rw [log_rpow hy'] at hl
    have hc := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    calc
      _ ≤ log (2*y) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) hy'.ne']
        linarith [rpow_pos_of_pos hy' (0.01:ℝ)]
  rw [logb,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact h.trans (by
    calc
      _ = 202 * y^(0.01:ℝ) * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left log_two_lower (by positivity))

/-- Concrete condition used to absorb the description into ε bits per site. -/
def Scale (X : ℕ) (ε : ℝ) : Prop :=
  1 ≤ X ∧ 1010 ≤ ε * (X : ℝ) ^ (0.009:ℝ)

theorem eventually_scale {ε : ℝ} (he : 0 < ε) : ∀ᶠ X in atTop, Scale X ε := by
  have h : Tendsto (fun X : ℕ => (X:ℝ) ^ (0.009:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.009)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,h.eventually (eventually_ge_atTop (1010/ε))]
    with X hx hs
  exact ⟨hx,(div_le_iff₀' he).mp hs⟩

private theorem transfer_power {x y : ℝ} (hx : 1 ≤ x) (hy : x^((26:ℝ)/25) ≤ y) :
    x^(0.009:ℝ) * x^((51:ℝ)/50) ≤ y^(0.99:ℝ) := by
  have hx' := zero_lt_one.trans_le hx
  rw [← rpow_add hx']
  refine le_trans ?_ (rpow_le_rpow (by positivity) hy (by norm_num : (0:ℝ) ≤ 0.99))
  rw [← rpow_mul hx'.le]
  exact rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem Scale.exponent {ε : ℝ} (h : Scale X ε) (he : 0 < ε)
    (hm : supportCut X < m) :
    5 * (X : ℝ)^((51:ℝ)/50) * logb 2 (m+1) ≤ ε * m := by
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast h.1
  have hy := (supportCut_lt hm).le
  have hy' := (one_le_rpow hx (by norm_num : (0:ℝ) ≤ 26/25)).trans hy
  have hb := transfer_power hx hy
  calc
    _ ≤ 5 * (X : ℝ)^((51:ℝ)/50) * (202 * (m : ℝ)^(0.01:ℝ)) :=
      mul_le_mul_of_nonneg_left (log_succ_small hy') (by positivity)
    _ = 1010 * ((X : ℝ)^((51:ℝ)/50) * (m : ℝ)^(0.01:ℝ)) := by ring
    _ ≤ ε * (X : ℝ) ^ (0.009:ℝ) * ((X : ℝ)^((51:ℝ)/50) * (m : ℝ)^(0.01:ℝ)) :=
      mul_le_mul_of_nonneg_right h.2 (by positivity)
    _ = ε * ((X : ℝ)^(0.009:ℝ) * (X : ℝ)^((51:ℝ)/50)) * (m : ℝ)^(0.01:ℝ) := by ring
    _ ≤ ε * (m : ℝ)^(0.99:ℝ) * (m : ℝ)^(0.01:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb he.le) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← rpow_add (zero_lt_one.trans_le hy'),
        show (0.99:ℝ) + 0.01 = 1 by norm_num, rpow_one]

/-- A uniform little-o estimate, explicitly quantified over m. -/
theorem eventual_exponent {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, supportCut X < m →
      5 * (X : ℝ)^((51:ℝ)/50) * logb 2 (m+1) ≤ ε * m := by
  filter_upwards [eventually_scale he] with X hs
  exact fun _ hm => hs.exponent he hm

end
end CarrierCount

#print axioms CarrierCount.family_card_exp
#print axioms CarrierCount.eventual_exponent