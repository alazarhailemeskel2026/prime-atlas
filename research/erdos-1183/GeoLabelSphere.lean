import GeoLabelUpper
import ForcedWordScales

/-!
# Natural-index norm labels and the cell convention

The natural-valued floor below agrees with the integer norm label.
For ℓ = l + 1 its rounded argument is exactly the cell integer used
by the forced-word construction, including the tie at a half-integer.
-/

set_option autoImplicit false

namespace GeoLabel

open Finset

noncomputable section

def sphere (ℓ n : ℕ) : ℕ :=
  ⌊(radix ℓ)^2 * energy (Y (D:=dim ℓ) (grid ℓ) (coeff ℓ) (radix ℓ) n 0 0)⌋₊

theorem sphere_eq (ℓ n : ℕ) :
    (sphere ℓ n:ℤ) = normLabel (grid ℓ) (coeff ℓ) (radix ℓ) n 0 (dim ℓ) 0 := by
  exact Int.natCast_floor_eq_floor
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

theorem sphere_at (ℓ x d z : ℕ) :
    (sphere ℓ (x + z*d):ℤ) =
    normLabel (grid ℓ) (coeff ℓ) (radix ℓ) x d (dim ℓ) z := by
  simp [sphere_eq, normLabel, energy, Y, phase]

private theorem floor_div (a b : ℕ) (hb : 0 < b) :
    ⌊(a:ℝ)/b⌋ = (↑(a/b):ℤ) := by
  have h := Nat.div_add_mod a b
  have ht := Nat.mod_lt a hb
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  apply Int.floor_eq_iff.mpr
  push_cast
  rw [le_div_iff₀ hp, div_lt_iff₀ hp, mul_comm, mul_comm _ (b:ℝ), mul_add, mul_one]
  constructor
  · exact_mod_cast (show b*(a/b) ≤ a by omega)
  · exact_mod_cast (show a < b*(a/b)+b by omega)

theorem nearest_cell (l n : ℕ) :
    nearest ((n:ℝ) / grid (l+1)) = (ForcedWord.cell l n : ℤ) := by
  have hp : 0 < (2:ℕ)^l := by positivity
  have he : ForcedWord.cell l n = (n+2^l) / 2^(l+1) := by
    rw [ForcedWord.cell,pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_div_right n hp]
  have hr : (n:ℝ) / grid (l+1) + 1/2 = ((n+2^l:ℕ):ℝ) / ((2^(l+1):ℕ):ℝ) := by
    unfold grid
    push_cast
    rw [pow_succ]
    field_simp
  rw [nearest, hr, he]
  exact floor_div _ _ (by positivity)

theorem sphere_cell {l x y : ℕ} (h : ForcedWord.cell l x = ForcedWord.cell l y) :
    sphere (l+1) x = sphere (l+1) y := by
  have hh := (nearest_cell l x).trans ((congrArg Nat.cast h).trans (nearest_cell l y).symm)
  simp only [sphere, energy, Y, phase, Nat.cast_zero, zero_mul, add_zero, gridRound, hh]

#print axioms sphere_at
#print axioms nearest_cell
#print axioms sphere_cell

end
end GeoLabel
