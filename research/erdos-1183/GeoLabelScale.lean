import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounded geometric coordinates and separation

Definitions for the geometric scale in Sections 10 and 13. The multiplier
`c` is the dilation divided by the coarse denominator, namely λ/g. A
coordinate indexed by `t : Fin D` uses exponent `t.val + 1`. The unrounded
lift retains the centering integer chosen at the rounded position. The
existence of a separating coordinate uses the first exponent for which
the scaled step falls at or below 1/2, including equality at the cut.
-/

set_option autoImplicit false

namespace GeoLabel

noncomputable section

/-- Rounding ties go to the larger integer. -/
def nearest (x : ℝ) : ℤ := ⌊x + 1/2⌋

def center (x : ℝ) : ℝ := x - nearest x

def gridRound (H x : ℝ) : ℝ := H * nearest (x / H)

theorem center_mem (x : ℝ) : -(1/2) ≤ center x ∧ center x < 1/2 := by
  unfold center nearest
  constructor <;> linarith only [Int.floor_le (x + 1/2), Int.lt_floor_add_one (x + 1/2)]

theorem center_abs (x : ℝ) : |center x| ≤ 1/2 :=
  abs_le.mpr ⟨(center_mem x).1, (center_mem x).2.le⟩

theorem center_sub_int (x : ℝ) (n : ℤ) : center (x - n) = center x := by
  unfold center nearest
  rw [sub_add_eq_add_sub, Int.floor_sub_intCast, Int.cast_sub]
  ring

/-- Multiplication by an integer dilation commutes with initial
fractional-part reduction when the result is subsequently centered. -/
theorem center_mul_fract (x : ℝ) (L : ℕ) :
    center ((L : ℝ) * Int.fract x) = center ((L : ℝ) * x) := by
  rw [Int.fract, mul_sub]
  convert center_sub_int ((L : ℝ) * x) ((L : ℤ) * ⌊x⌋) using 1
  push_cast
  rfl

theorem gridRound_error {H : ℝ} (hH : 0 < H) (x : ℝ) :
    |x - gridRound H x| ≤ H/2 := by
  have h : x - gridRound H x = H * center (x / H) := by
    unfold gridRound center
    rw [mul_sub, mul_div_cancel₀ _ hH.ne']
  rw [h, abs_mul, abs_of_pos hH]
  linarith only [mul_le_mul_of_nonneg_left (center_abs (x/H)) hH.le]

/-- Shift by one grid period, also at the rounding cut. -/
theorem gridRound_add {H : ℝ} (hH : 0 < H) (x : ℝ) (a : ℤ) :
    gridRound H (x + H * a) = gridRound H x + H * a := by
  unfold gridRound nearest
  rw [add_div, mul_div_cancel_left₀ _ hH.ne', add_right_comm, Int.floor_add_intCast,
    Int.cast_add, mul_add]

variable {D : ℕ}

/-- The uncentered coordinate evaluated at the rounded argument. -/
def phase (H c q x d : ℝ) (j : ℕ) (t : Fin D) : ℝ :=
  c * gridRound H (x + j*d) / q^(t.val + 1)

/-- The recorded centered coordinate. -/
def Y (H c q x d : ℝ) (j : ℕ) (t : Fin D) : ℝ :=
  center (phase H c q x d j t)

/-- Undo rounding without changing the centering integer. -/
def Z (H c q x d : ℝ) (j : ℕ) (t : Fin D) : ℝ :=
  c * (x + j*d) / q^(t.val + 1) - nearest (phase H c q x d j t)

/-- Agreement with the definition in terms of dilating `X_t`. -/
theorem Y_eq (H g q x d : ℝ) (L j : ℕ) (t : Fin D) :
    Y H (L/g) q x d j t =
      center ((L : ℝ) * Int.fract (gridRound H (x + j*d) / (g * q^(t.val + 1)))) := by
  rw [center_mul_fract]
  unfold Y phase
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem lift_error {H c q : ℝ} (hH : 0 < H) (hc : 0 ≤ c) (hq : 1 ≤ q)
    (x d : ℝ) (j : ℕ) (t : Fin D) :
    |Z H c q x d j t - Y H c q x d j t| ≤ c * H / 2 := by
  have hpow : 1 ≤ q^(t.val + 1) := one_le_pow₀ hq
  have hp : 0 < q^(t.val + 1) := zero_lt_one.trans_le hpow
  unfold Z Y center
  rw [sub_sub_sub_cancel_right]
  unfold phase
  rw [← sub_div, ← mul_sub, abs_div, abs_of_pos hp, abs_mul, abs_of_nonneg hc]
  apply (div_le_self (mul_nonneg hc (abs_nonneg _)) hpow).trans
  linarith only [mul_le_mul_of_nonneg_left (gridRound_error hH (x + j*d)) hc]

/-- Some radix digit puts a step in the interval [1/(2q),1/2]. -/
theorem radix_coordinate {q w : ℝ} (hq : 1 ≤ q) (hw : 1 ≤ w) (D : ℕ)
    (hD : w ≤ q^D / 2) :
    ∃ t : Fin D, 1/2 ≤ q * (w / q^(t.val + 1)) ∧ w / q^(t.val + 1) ≤ 1/2 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  induction D with
  | zero =>
    rw [pow_zero] at hD
    linarith
  | succ n ih =>
    by_cases h : w ≤ q^n / 2
    · obtain ⟨t, hl, hu⟩ := ih h
      exact ⟨⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, hl, hu⟩
    refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
    · change 1/2 ≤ q * (w / q^(n + 1))
      rw [pow_succ, ← div_div, mul_div_cancel₀ _ hq0.ne']
      apply (le_div_iff₀ (pow_pos hq0 n)).mpr
      linarith only [h]
    · exact (div_le_iff₀ (pow_pos hq0 (n+1))).mpr (by linarith only [hD])

private theorem shift_separation {a q : ℝ} (hq : 1 ≤ q)
    (hl : 1/2 ≤ q * a) (hu : a ≤ 1/2) (r : ℤ) :
    1/2 ≤ |q * (a - r)| := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  by_cases hr : r ≤ 0
  · have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast hr
    exact le_trans (by linarith only [hl, mul_nonpos_of_nonneg_of_nonpos hq0 hr'])
      (le_abs_self _)
  · have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
    have hv : 1/2 ≤ (r : ℝ) - a := by linarith only [hr', hu]
    exact le_trans (by linarith only [hq, mul_le_mul_of_nonneg_left hv hq0])
      (neg_le_abs _)

/-- Undoing the rounding gives separated scaled vectors for every
pair whose unrounded step is in the radix window. -/
theorem lifted_separation (H c q x d : ℝ) (a b D : ℕ)
    (hq : 1 ≤ q) (hl : 1 ≤ c * d * ((b : ℝ) - a))
    (hu : c * d * ((b : ℝ) - a) ≤ q^D / 2) :
    ∃ t : Fin D, 1/2 ≤ |q * Z H c q x d b t - q * Z H c q x d a t| := by
  obtain ⟨t, ht, ht'⟩ := radix_coordinate hq hl D hu
  refine ⟨t, ?_⟩
  have h := shift_separation hq ht ht'
    (nearest (phase H c q x d b t) - nearest (phase H c q x d a t))
  rw [Int.cast_sub] at h
  unfold Z
  convert h using 2
  ring

#print axioms Y_eq
#print axioms lift_error
#print axioms lifted_separation

end
end GeoLabel
