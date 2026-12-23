import GeoLabelReading
import GeoLabelSphere
import MatrixLabelDyadic

/-!
# Shared coordinate convention

The three index families use the same half-up rounding. At index
ℓ = l+1 the quotient is the cell of exponent l in ForcedWord.
This file translates agreement of those integer cells to all the
rounded samples used by the slow labels. A subinterval of an ordinary
word keeps the original step scale and index cutoffs.
-/

set_option autoImplicit false
open GeoLabel ForcedWord
noncomputable section

namespace RealizedLabels

variable {c : Config} {m x y k d i j ℓ : ℕ} {u v : ℝ}

/-- Equality of the retained rounded values starting at a real cutoff. -/
def Agree (c : Config) (u : ℝ) (x y : ℕ) : Prop :=
  ∀ l, c.retained (l+1) → u ≤ (l:ℝ)+1 → cell l x = cell l y

theorem Agree.mono (h : Agree c u x y) (hu : u ≤ v) : Agree c v x y :=
  fun l hl hv => h l hl (hu.trans hv)

theorem Agree.round (h : Agree c u x y) (hp : 1 ≤ ℓ) (hr : c.retained ℓ)
    (hu : u ≤ ℓ) : nearest ((x:ℝ)/grid ℓ) = nearest ((y:ℝ)/grid ℓ) := by
  cases ℓ with
  | zero => omega
  | succ l =>
    have ht : u ≤ (l:ℝ)+1 := by simpa using hu
    exact (nearest_cell l x).trans ((congrArg Nat.cast (h l hr ht)).trans (nearest_cell l y).symm)

theorem Agree.norm (h : Agree c u x y) (hp : 1 ≤ ℓ) (hr : c.retained ℓ)
    (hu : u ≤ ℓ) : sphere ℓ x = sphere ℓ y := by
  cases ℓ with
  | zero => omega
  | succ l => exact sphere_cell (h l hr (by simpa using hu))

theorem Agree.high (h : Agree c u x y) (hu : u ≤ ℓ) :
    ∀ l, c.retained (l+1) → ℓ ≤ l+1 → cell l x = cell l y := by
  intro l hl hle
  exact h l hl (hu.trans (by exact_mod_cast hle))

theorem ordinary_agree (h : c.ordinary m x d k) (hi : i < k) (hj : j < k)
    (hu : (m:ℝ)^(1.001:ℝ) < u) : Agree c u (x + i*d) (x + j*d) := by
  intro l hl hut
  have ht : (m:ℝ)^(1001/1000:ℝ) < (l:ℝ)+1 := by
    rw [show (1001/1000:ℝ) = (1.001:ℝ) by norm_num]
    exact hu.trans_le hut
  exact (h i hi l hl ht).trans (h j hj l hl ht).symm

theorem internal_agree (h : c.internal m x d k) (hi : i < k) (hj : j < k) :
    Agree c ((c.U m:ℝ)+1) (x + i*d) (x + j*d) := by
  intro l hl hut
  have ht : c.U m ≤ l := Nat.cast_le.mp (le_of_add_le_add_right hut)
  exact (h i hi l hl ht).trans (h j hj l hl ht).symm

/-- The same observation at two arbitrary sites with matching rounded ticks. -/
theorem reading_congr {x d y e : ℝ}
    (h : nearest ((x+i*d)/grid ℓ) = nearest ((y+j*e)/grid ℓ)) :
    reading ℓ x d i = reading ℓ y e j := by
  have ht : (samples ℓ x d).ticks i = (samples ℓ y e).ticks j := by
    rw [ticks_eq, ticks_eq, h]
  apply Prod.ext
  · funext t
    change xObs ℓ x d i t = xObs ℓ y e j t
    rw [xObs, xObs, MatrixLabel.Grid.cell, MatrixLabel.Grid.cell, ht]
  apply Prod.ext
  · funext t
    change yObs ℓ x d i t = yObs ℓ y e j t
    rw [yObs, yObs, ht]
  change bit ℓ x d i = bit ℓ y e j
  rw [bit_eq, bit_eq, h]

theorem reading_at (ℓ x d z : ℕ) :
    reading ℓ (x+z*d:ℕ) 0 0 = reading ℓ x d z := by
  apply reading_congr
  simp

theorem bit_at (ℓ x d z : ℕ) :
    bit ℓ (x+z*d:ℕ) 0 0 = bit ℓ x d z := by
  simp only [bit_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_mul, add_zero]

theorem Agree.reading (h : Agree c u x y) (hp : 1 ≤ ℓ) (hr : c.retained ℓ)
    (hu : u ≤ ℓ) : GeoLabel.reading ℓ x 0 0 = GeoLabel.reading ℓ y 0 0 := by
  apply reading_congr
  simpa using h.round hp hr hu

theorem Agree.bit (h : Agree c u x y) (hp : 1 ≤ ℓ) (hr : c.retained ℓ)
    (hu : u ≤ ℓ) : GeoLabel.bit ℓ x 0 0 = GeoLabel.bit ℓ y 0 0 :=
  congrArg (fun w => w.2.2) (h.reading hp hr hu)

theorem ordinary_ticks (h : c.ordinary m x d k) (hi : i < k) (hj : j < k)
    (hr : c.retained ℓ) (hu : (m:ℝ)^(1.001:ℝ) < ℓ) :
    MatrixLabel.Grid.nearest ℓ ((x:ℝ)+i*(d:ℝ)) = MatrixLabel.Grid.nearest ℓ ((x:ℝ)+j*(d:ℝ)) := by
  have hp : 0 < ℓ := Nat.cast_pos.mp
    (lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg m) (1.001:ℝ)) hu)
  have he := (ordinary_agree h hi hj hu).round hp hr le_rfl
  simp only [Nat.cast_add, Nat.cast_mul] at he
  exact he

#print axioms Agree.round
#print axioms ordinary_agree
#print axioms reading_at
#print axioms ordinary_ticks

end RealizedLabels
