import MatrixLabelCost
import Mathlib.Data.Int.ModEq

/-!
# Exact arithmetic of a rounded scalar frequency

For grid size H, the normalized arguments are a = n/H + 1/2 and d = step/H.
At resolution R the normalized frequency u is R H times the original
frequency. The hypothesis |u| ≤ 1 suffices throughout. Offsets are signed
integers, so the anchor can be placed anywhere on a progression. This proves
the rounded identities of Section 11 before counting their possible words.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

/-- The ordinary residue description of a circle bin. -/
theorem bin_fract (R : ℕ) (hR : 0 < R) (x : ℝ) :
    ⌊(R : ℝ) * Int.fract x⌋ = ⌊(R : ℝ) * x⌋ % (R : ℤ) := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hl : 0 ≤ ⌊(R : ℝ) * Int.fract x⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hr.le (Int.fract_nonneg _))
  have hu : ⌊(R : ℝ) * Int.fract x⌋ < (R : ℤ) := by
    rw [Int.floor_lt, Int.cast_natCast]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left (Int.fract_lt_one x) hr)
  rw [← Int.emod_eq_of_lt hl hu]
  apply Int.ModEq.eq
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨⌊x⌋, ?_⟩
  have h : (R : ℝ) * Int.fract x = R * x - ((R * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract, mul_sub]; push_cast; rfl
  rw [h, Int.floor_sub_intCast, sub_add_cancel]

theorem abs_fract_le (x : ℝ) : |Int.fract x| ≤ 1 := by
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one x).le

theorem abs_offset {T : ℕ} {j : ℤ} (hj : |j| ≤ (T : ℤ)) : |(j : ℝ)| ≤ (T : ℝ) := by
  exact_mod_cast hj

/-- Normalized start and step, including the half-unit rounding shift. -/
structure Grid where
  a : ℝ
  d : ℝ

namespace Grid

variable (q : Grid) (R : ℕ) (u : ℝ) (j : ℤ)

def ticks : ℤ := ⌊q.a + j * q.d⌋

def carry : ℤ := ⌊Int.fract q.a + j * Int.fract q.d⌋

def parity : ℤ := q.ticks j % 2

def cell : ℤ := ⌊u * q.ticks j⌋ % (R : ℤ)

def slope : ℤ := ⌊u * q.d⌋ % (R : ℤ)

/-- The unreduced bin error. -/
def error : ℤ :=
  ⌊Int.fract (u * q.ticks 0) + j * Int.fract (u * q.d) +
    u * (q.carry j - j * Int.fract q.d)⌋

/-- Quotient on reducing the known linear part and its error. -/
def wrap : ℤ := (q.cell R u 0 + j * q.slope R u + q.error u j) / (R : ℤ)

theorem literal_cell {H n d θ : ℝ} (hR : 0 < R) :
    (Grid.mk (n / H + 1/2) (d / H)).cell R (R * θ * H) j =
      ⌊(R : ℝ) * Int.fract (θ * (H * ⌊(n + j*d)/H + 1/2⌋))⌋ := by
  rw [bin_fract R hR]
  unfold cell ticks
  have he : n / H + 1/2 + j * (d/H) = (n + j*d)/H + 1/2 := by
    rw [add_div, mul_div_assoc]
    ring
  dsimp
  rw [he]
  ring_nf

theorem literal_slope {H n d θ : ℝ} (hH : H ≠ 0) (hR : 0 < R) :
    (Grid.mk (n / H + 1/2) (d / H)).slope R (R * θ * H) =
      ⌊(R : ℝ) * Int.fract (θ * d)⌋ := by
  rw [bin_fract R hR]
  unfold slope
  dsimp
  rw [mul_assoc ((R : ℝ) * θ) H, mul_div_cancel₀ d hH, mul_assoc]

@[simp] theorem ticks_zero : q.ticks 0 = ⌊q.a⌋ := by simp [ticks]

@[simp] theorem carry_zero : q.carry 0 = 0 := by simp [carry]

@[simp] theorem error_zero : q.error u 0 = 0 := by simp [error]

@[simp] theorem wrap_zero (hR : 0 < R) : q.wrap R u 0 = 0 := by
  simp only [wrap, zero_mul, add_zero, error_zero, cell]
  exact Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (by omega))
    (Int.emod_lt_of_pos _ (by omega))

theorem ticks_eq :
    q.ticks j = ⌊q.a⌋ + j * ⌊q.d⌋ + q.carry j := by
  unfold ticks carry
  have he : q.a + j * q.d = ((⌊q.a⌋ + j * ⌊q.d⌋ : ℤ) : ℝ) +
      (Int.fract q.a + j * Int.fract q.d) := by
    simp only [Int.fract]
    push_cast
    ring
  rw [he, Int.floor_intCast_add]

theorem parity_eq :
    q.parity j = (⌊q.a⌋ % 2 + j * (⌊q.d⌋ % 2) + q.carry j) % 2 := by
  rw [parity, ticks_eq]
  exact (((Int.mod_modEq _ 2).add ((Int.mod_modEq _ 2).mul_left j)).add_right _).symm.eq

theorem before_reduction :
    ⌊u * q.ticks j⌋ = ⌊u * q.ticks 0⌋ + j * ⌊u * q.d⌋ + q.error u j := by
  have he : u * q.ticks j =
      ((⌊u * q.ticks 0⌋ + j * ⌊u * q.d⌋ : ℤ) : ℝ) +
      (Int.fract (u * q.ticks 0) + j * Int.fract (u * q.d) +
        u * (q.carry j - j * Int.fract q.d)) := by
    rw [ticks_eq, ticks_zero]
    simp only [Int.fract]
    push_cast
    ring
  rw [he, Int.floor_intCast_add, error]

/-- The x-coordinate formula modulo Q, valid at either resolution. -/
theorem cell_eq :
    q.cell R u j = (q.cell R u 0 + j * q.slope R u + q.error u j) % (R : ℤ) := by
  unfold cell slope
  rw [before_reduction]
  exact (((Int.mod_modEq _ (R : ℤ)).add
    ((Int.mod_modEq _ (R : ℤ)).mul_left j)).add_right _).symm.eq

/-- The matrix-entry formula keeps the ordinary, integral wrapping term. -/
theorem cell_exact :
    q.cell R u j = q.cell R u 0 + j * q.slope R u + q.error u j - R * q.wrap R u j := by
  rw [cell_eq, wrap]
  exact eq_sub_of_add_eq (Int.emod_add_mul_ediv _ _)

theorem cell_range (hR : 0 < R) : 0 ≤ q.cell R u j ∧ q.cell R u j < R :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem slope_range (hR : 0 < R) : 0 ≤ q.slope R u ∧ q.slope R u < R :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem carry_residual : |(q.carry j : ℝ) - j * Int.fract q.d| ≤ 1 := by
  unfold carry
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg q.a,
    Int.lt_floor_add_one (Int.fract q.a + j * Int.fract q.d)],
    by linarith [Int.fract_lt_one q.a,
      Int.floor_le (Int.fract q.a + j * Int.fract q.d)]⟩

variable {T : ℕ}

theorem carry_bound (hj : |j| ≤ (T : ℤ)) : |q.carry j| ≤ ((T + 1 : ℕ) : ℤ) := by
  apply abs_floor_le
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h := mul_le_mul (abs_offset hj) (abs_fract_le q.d) (abs_nonneg _) (Nat.cast_nonneg _)
  push_cast
  linarith [abs_fract_le q.a]

theorem error_bound (hu : |u| ≤ 1) (hj : |j| ≤ (T : ℤ)) :
    |q.error u j| ≤ ((T + 2 : ℕ) : ℤ) := by
  apply abs_floor_le
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_mul]
  have h := mul_le_mul (abs_offset hj) (abs_fract_le (u * q.d))
    (abs_nonneg _) (Nat.cast_nonneg _)
  have h' := mul_le_mul hu (q.carry_residual j) (abs_nonneg _) zero_le_one
  push_cast
  linarith [abs_fract_le (u * q.ticks 0)]

theorem wrap_bound (hR : 0 < R) (hu : |u| ≤ 1) (hj : |j| ≤ (T : ℤ)) :
    |q.wrap R u j| ≤ ((2*T + 3 : ℕ) : ℤ) := by
  have hr : 0 < (R : ℤ) := by omega
  have hy : |q.cell R u 0| ≤ R := by
    rw [abs_of_nonneg (q.cell_range R u 0 hR).1]
    exact (q.cell_range R u 0 hR).2.le
  have hv : |q.slope R u| ≤ R := by
    rw [abs_of_nonneg (q.slope_range R u hR).1]
    exact (q.slope_range R u hR).2.le
  have he := q.error_bound u j hu hj
  let A := q.cell R u 0 + j * q.slope R u + q.error u j
  have ha : |A| ≤ ((2*T + 3 : ℕ) : ℤ) * R := by
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul]
    have h := mul_le_mul hj hv (abs_nonneg _) (Nat.cast_nonneg _)
    push_cast at he ⊢
    nlinarith [(show 0 ≤ (T : ℤ) by omega)]
  have ha' : |(A : ℝ)| ≤ ((2*T + 3 : ℕ) : ℝ) * R := by exact_mod_cast ha
  have hd : |(A : ℝ) / R| ≤ ((2*T + 3 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg R : 0 ≤ (R : ℝ))]
    exact (div_le_iff₀ (by exact_mod_cast hR)).mpr ha'
  have hb := abs_floor_le hd
  rwa [Int.floor_div_natCast, Int.floor_intCast] at hb

end Grid
#print axioms Grid.cell_exact
#print axioms Grid.error_bound
#print axioms Grid.wrap_bound

end
end MatrixLabel
