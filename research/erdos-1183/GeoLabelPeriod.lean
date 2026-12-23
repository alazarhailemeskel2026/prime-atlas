import GeoLabelSphere

/-!
# Common periods of the norm labels

For t in the retained geometric dimension the denominator
g q^(t+1) is a power of two of exponent at most 9ℓ. Its multiples
are also multiples of the rounding grid. Therefore all sites with
the same residue modulo 2^(C U), for C ≥ 9 and ℓ ≤ U, give the
same norm label.
-/

set_option autoImplicit false

namespace GeoLabel

noncomputable section

private theorem power_multiple {u v : ℕ} (h : u ≤ v) (d : ℕ) :
    ∃ a : ℤ, (2:ℝ)^v * d = 2^u * a := by
  refine ⟨((2:ℤ)^(v-u)) * d, ?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

theorem round_power_add {ℓ v : ℕ} (h : ℓ ≤ v) (x d : ℕ) :
    gridRound (grid ℓ) (↑(x + 2^v * d : ℕ)) =
      gridRound (grid ℓ) x + (2:ℝ)^v * d := by
  obtain ⟨a,ha⟩ := power_multiple h d
  push_cast
  rw [ha]
  exact gridRound_add (grid_pos ℓ) x a

theorem coordinate_bits {ℓ : ℕ} (hl : 1 ≤ ℓ) (t : Fin (dim ℓ)) :
    5*ℓ + depth ℓ * (t.val+1) ≤ 9*ℓ := by
  have ha := Nat.mul_le_mul_left (depth ℓ) (show t.val+1 ≤ dim ℓ from t.isLt)
  have hb := (radix_bits hl).2
  have hc := dim_le hl
  omega

private theorem denominator (ℓ : ℕ) (t : Fin (dim ℓ)) :
    coarse ℓ * (radix ℓ)^(t.val+1) = (2:ℝ)^(5*ℓ + depth ℓ * (t.val+1)) := by
  rw [coarse, grid, radix, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm ℓ 5]

private theorem y_add_power {ℓ v : ℕ} (hl : 1 ≤ ℓ) (h : 9*ℓ ≤ v) (x d : ℕ) :
    Y (D:=dim ℓ) (grid ℓ) (coeff ℓ) (radix ℓ) (x+2^v*d:ℕ) 0 0 =
      Y (grid ℓ) (coeff ℓ) (radix ℓ) x 0 0 := by
  funext t
  obtain ⟨a, ha⟩ := power_multiple ((coordinate_bits hl t).trans h) d
  rw [coeff, Y_eq, Y_eq, denominator]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [round_power_add (show ℓ ≤ v by omega), ha, add_div,
    mul_div_cancel_left₀ _ (by positivity), Int.fract_add_intCast]

theorem sphere_power {ℓ v : ℕ} (hl : 1 ≤ ℓ) (h : 9*ℓ ≤ v) (x : ℕ) :
    sphere ℓ (x % 2^v) = sphere ℓ x := by
  have he := y_add_power hl h (x % 2^v) (x / 2^v)
  rw [Nat.mod_add_div] at he
  rw [sphere, sphere, he]

theorem sphere_mod {ℓ x y U C : ℕ} (hl : 1 ≤ ℓ) (hu : ℓ ≤ U) (hc : 9 ≤ C)
    (h : x % 2^(C*U) = y % 2^(C*U)) : sphere ℓ x = sphere ℓ y := by
  have ht := Nat.mul_le_mul hc hu
  rw [← sphere_power hl ht x, ← sphere_power hl ht y, h]

#print axioms round_power_add
#print axioms sphere_mod

end
end GeoLabel
