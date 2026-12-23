import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size estimates at the paper's geometric scales

These definitions retain the floors and ceilings in the formulas for
the geometric progression of indices, dimension, radix and dilation.
For all large indices we prove a factorial estimate strong enough to
absorb the dilation, powers of the index and the length factor in the
multiplicity proof. The radix estimates include the two-sided precision
inequality and, for large indices, a uniform upper bound by the grid.
-/

set_option autoImplicit false

namespace GeoLabel

open Real Finset Filter

noncomputable section

def index (j : ℕ) : ℕ := ⌊(6/5 : ℝ)^j⌋₊

def dim (ℓ : ℕ) : ℕ := ⌈(ℓ:ℝ)^(0.005:ℝ)⌉₊

def depth (ℓ : ℕ) : ℕ := ⌈3 * (ℓ:ℝ) / dim ℓ⌉₊

def radix (ℓ : ℕ) : ℝ := 2 ^ depth ℓ

def cutoff (ℓ : ℕ) : ℕ := ⌊(ℓ:ℝ)^(0.965:ℝ)⌋₊

def dilation (ℓ : ℕ) : ℕ := (range (cutoff ℓ)).lcm Nat.succ

def grid (ℓ : ℕ) : ℝ := 2^ℓ

def coarse (ℓ : ℕ) : ℝ := (grid ℓ)^5

def width (ℓ : ℕ) : ℝ := 1/(ℓ:ℝ)^12

def coeff (ℓ : ℕ) : ℝ := dilation ℓ / coarse ℓ

def mesh (ℓ : ℕ) : ℝ := 1 / ((dilation ℓ:ℝ) * (ℓ:ℝ)^12)

theorem grid_pos (ℓ : ℕ) : 0 < grid ℓ := by unfold grid; positivity

theorem one_le_grid (ℓ : ℕ) : 1 ≤ grid ℓ := one_le_pow₀ (by norm_num)

theorem one_le_radix (ℓ : ℕ) : 1 ≤ radix ℓ := one_le_pow₀ (by norm_num)

theorem dilation_pos (ℓ : ℕ) : 0 < dilation ℓ := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)

theorem dvd_dilation {ℓ h : ℕ} (hh : 0 < h) (hu : h ≤ cutoff ℓ) : h ∣ dilation ℓ := by
  cases h with
  | zero => omega
  | succ h => exact Finset.dvd_lcm (mem_range.mpr hu)

theorem dilation_le (ℓ : ℕ) : dilation ℓ ≤ (cutoff ℓ)^(cutoff ℓ) := by
  refine (Nat.le_of_dvd (Nat.factorial_pos (cutoff ℓ)) ?_).trans (Nat.factorial_le_pow _)
  apply Finset.lcm_dvd
  intro i hi
  exact Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi)

theorem dim_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : dim ℓ ≤ ℓ := by
  apply Nat.ceil_le.mpr
  exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hℓ : 1 ≤ (ℓ : ℝ))
    (by norm_num : (0.005:ℝ) ≤ 1)).trans_eq (rpow_one _)

theorem dim_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < dim ℓ :=
  Nat.ceil_pos.mpr (rpow_pos_of_pos (by exact_mod_cast (show 0 < ℓ from hℓ)) _)

theorem cutoff_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : cutoff ℓ ≤ ℓ := by
  have h : (cutoff ℓ:ℝ) ≤ (ℓ:ℝ)^(0.965:ℝ) := Nat.floor_le (by positivity)
  exact Nat.cast_le.mp (h.trans ((rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hℓ : 1 ≤ (ℓ:ℝ)) (by norm_num : (0.965:ℝ) ≤ 1)).trans_eq (rpow_one _)))

theorem radix_bits {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    3*ℓ ≤ depth ℓ * dim ℓ ∧ depth ℓ * dim ℓ ≤ 3*ℓ + dim ℓ := by
  have hp : 0 < (dim ℓ : ℝ) := by exact_mod_cast dim_pos hℓ
  have h₁ : 3 * (ℓ:ℝ) / dim ℓ ≤ depth ℓ := Nat.le_ceil _
  have h₂ : (depth ℓ:ℝ) < 3 * (ℓ:ℝ) / dim ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · exact_mod_cast (div_le_iff₀ hp).mp h₁
  · have h₃ := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add.mpr h₂)
    have : (depth ℓ:ℝ) * dim ℓ ≤ 3 * (ℓ:ℝ) + dim ℓ := by linarith
    exact_mod_cast this

theorem radix_range {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (grid ℓ)^3 ≤ (radix ℓ)^(dim ℓ) ∧
      (radix ℓ)^(dim ℓ) ≤ (grid ℓ)^3 * 2^(dim ℓ) := by
  unfold grid radix
  rw [← pow_mul, ← pow_mul, Nat.mul_comm ℓ 3, ← pow_add]
  exact ⟨pow_le_pow_right₀ (by norm_num) (radix_bits hℓ).1,
    pow_le_pow_right₀ (by norm_num) (radix_bits hℓ).2⟩

theorem radix_le {ℓ : ℕ} (h : 3 ≤ dim ℓ) : radix ℓ ≤ grid ℓ := by
  have h' : 3 ≤ (dim ℓ:ℝ) := by exact_mod_cast h
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by linarith : 0 < (dim ℓ:ℝ))).mpr
  linarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) ℓ)]

private theorem log_bound {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 200 * x^(0.01:ℝ) := by
  have h₂ : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hx (0.01:ℝ))
  rw [log_rpow hx] at h
  rw [logb, div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  exact le_trans (by linarith only [h]) (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 200 * x^(0.01:ℝ)))

private theorem bit_budget {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h : 2800 ≤ (ℓ:ℝ)^(0.025:ℝ)) :
    (ℓ:ℝ)^(13 + cutoff ℓ) ≤ grid ℓ := by
  have hl : 1 ≤ (ℓ:ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hp := zero_lt_one.trans_le hl
  have hc : (cutoff ℓ:ℝ) ≤ (ℓ:ℝ)^(0.965:ℝ) := Nat.floor_le (by positivity)
  have h₁ : ((13 + cutoff ℓ : ℕ):ℝ) ≤ 14 * (ℓ:ℝ)^(0.965:ℝ) := by
    push_cast
    linarith only [hc, one_le_rpow hl (by norm_num : (0:ℝ) ≤ 0.965)]
  unfold grid
  rw [← rpow_natCast (2:ℝ) ℓ, ← logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity), logb_pow]
  calc
    _ ≤ (14 * (ℓ:ℝ)^(0.965:ℝ)) * (200 * (ℓ:ℝ)^(0.01:ℝ)) :=
      mul_le_mul h₁ (log_bound hp) (logb_nonneg (by norm_num) hl) (by positivity)
    _ = 2800 * ((ℓ:ℝ)^(0.965:ℝ) * (ℓ:ℝ)^(0.01:ℝ)) := by ring
    _ ≤ (ℓ:ℝ)^(0.025:ℝ) * ((ℓ:ℝ)^(0.965:ℝ) * (ℓ:ℝ)^(0.01:ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (ℓ:ℝ) := by
      rw [← rpow_add hp, ← rpow_add hp, show (0.025:ℝ) + (0.965 + 0.01) = 1 by norm_num,
        rpow_one]

/-- The growth conditions used in the remaining finite estimates. -/
structure Large (ℓ : ℕ) : Prop where
  lower : 6 ≤ ℓ
  dimension : 3 ≤ dim ℓ
  budget : 2 * (ℓ:ℝ)^12 * dilation ℓ ≤ grid ℓ

theorem eventually_large : ∀ᶠ ℓ : ℕ in atTop, Large ℓ := by
  have h₁ : Tendsto (fun ℓ : ℕ => (ℓ:ℝ)^(0.005:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.005)).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun ℓ : ℕ => (ℓ:ℝ)^(0.025:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.025)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6, h₁.eventually (eventually_ge_atTop 3),
    h₂.eventually (eventually_ge_atTop 2800)] with ℓ h₀ hD hB
  have hℓ : 2 ≤ ℓ := by omega
  refine ⟨h₀, ?_, ?_⟩
  · have : 3 ≤ (dim ℓ:ℝ) := hD.trans (Nat.le_ceil _)
    exact_mod_cast this
  · have hL : (dilation ℓ:ℝ) ≤ (ℓ:ℝ)^(cutoff ℓ) := by
      exact_mod_cast (dilation_le ℓ).trans (Nat.pow_le_pow_left (cutoff_le (by omega)) _)
    refine le_trans ?_ (bit_budget hℓ hB)
    rw [pow_add, show 13 = 12 + 1 by decide, pow_succ _ 12, mul_comm ((ℓ:ℝ)^12)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (by positivity))
      hL (by positivity) (by positivity)

#print axioms dvd_dilation
#print axioms radix_range
#print axioms eventually_large

end
end GeoLabel
