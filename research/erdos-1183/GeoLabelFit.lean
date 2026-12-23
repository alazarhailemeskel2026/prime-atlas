import GeoLabelGrowth
import GeoLabelNorm

/-!
# The precision inequalities from the geometric parameters

At a geometric index ℓ satisfying the explicit largeness conditions of
`GeoLabelGrowth`, the interval H⁵ ≤ d ≤ H⁷ and k ≤ ℓ² suffices for the
entire finite norm-label argument. The rounding displacement in a uniform
mesh coordinate is also bounded by a single cell width.
-/

set_option autoImplicit false

namespace GeoLabel

noncomputable section

namespace Large

variable {ℓ k : ℕ} {d : ℝ}

theorem base (h : Large ℓ) : 1 ≤ (ℓ:ℝ) := by
  exact_mod_cast (show 1 ≤ ℓ from le_trans (by decide) h.lower)

theorem allowance (h : Large ℓ) {u : ℝ} (hu : u ≤ (ℓ:ℝ)^12) :
    2 * u * dilation ℓ ≤ grid ℓ :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num))
    (Nat.cast_nonneg _)).trans h.budget

theorem mesh_step (h : Large ℓ) :
    grid ℓ / coarse ℓ ≤ mesh ℓ := by
  have hH := grid_pos ℓ
  have hL : 0 < (dilation ℓ:ℝ) := by exact_mod_cast dilation_pos ℓ
  have hp := zero_lt_one.trans_le h.base
  unfold mesh coarse
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ grid ℓ * grid ℓ := by
      apply mul_le_mul_of_nonneg_left _ hH.le
      linarith only [h.budget, hH]
    _ = (grid ℓ)^2 := by ring
    _ ≤ (grid ℓ)^5 := pow_le_pow_right₀ (one_le_grid ℓ) (by decide)
    _ = _ := by rw [one_mul]

theorem coeff_error (h : Large ℓ) :
    coeff ℓ * grid ℓ ≤ width ℓ := by
  have hL : 0 < (dilation ℓ:ℝ) := by exact_mod_cast dilation_pos ℓ
  calc
    _ = (dilation ℓ:ℝ) * (grid ℓ / coarse ℓ) := by unfold coeff; ring
    _ ≤ (dilation ℓ:ℝ) * mesh ℓ := mul_le_mul_of_nonneg_left h.mesh_step hL.le
    _ = width ℓ := by
      unfold width mesh
      rw [mul_comm (dilation ℓ:ℝ) ((ℓ:ℝ)^12), ← div_div, mul_div_cancel₀ _ hL.ne']

theorem span (h : Large ℓ) (hd : d ≤ (grid ℓ)^7) (hd₀ : 0 ≤ d)
    (hk : (k:ℝ) ≤ (ℓ:ℝ)^2) :
    coeff ℓ * d * k ≤ (radix ℓ)^(dim ℓ) / 2 := by
  have hH := grid_pos ℓ
  have hA := h.allowance (hk.trans (pow_le_pow_right₀ h.base
    (by decide : 2 ≤ 12)))
  apply le_trans _ (div_le_div_of_nonneg_right
    (radix_range (by exact_mod_cast h.base : 1 ≤ ℓ)).1 (by norm_num))
  unfold coeff coarse
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ = 2 * (k:ℝ) * dilation ℓ * d := by ring
    _ ≤ grid ℓ * (grid ℓ)^7 := mul_le_mul hA hd hd₀ hH.le
    _ = _ := by ring

theorem energy_bound (h : Large ℓ) :
    (radix ℓ)^2 * (dim ℓ:ℝ) * (coeff ℓ * grid ℓ) ≤ 1/2 := by
  have hH := grid_pos ℓ
  have hD : (dim ℓ:ℝ) ≤ (ℓ:ℝ) := by
    exact_mod_cast dim_le (by exact_mod_cast h.base : 1 ≤ ℓ)
  have hA := h.allowance (hD.trans (le_self_pow₀ h.base (by decide : 12 ≠ 0)))
  have hQ := pow_le_pow_left₀ (zero_le_one.trans (one_le_radix ℓ)) (radix_le h.dimension) 2
  unfold coeff coarse
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ = ((radix ℓ)^2 * (2*(dim ℓ:ℝ)*dilation ℓ)) * grid ℓ := by ring
    _ ≤ ((grid ℓ)^2 * grid ℓ) * grid ℓ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hQ hA (by positivity) (by positivity)) hH.le
    _ = (grid ℓ)^4 := by ring
    _ ≤ (grid ℓ)^5 := pow_le_pow_right₀ (one_le_grid ℓ) (by decide)
    _ = _ := by rw [one_mul]

theorem narrow (h : Large ℓ) (hk : (k:ℝ) ≤ (ℓ:ℝ)^2) :
    2 * (k:ℝ) * (width ℓ + coeff ℓ * grid ℓ) < 1 := by
  have hp := zero_lt_one.trans_le h.base
  have h₄ : (4:ℝ) < (ℓ:ℝ)^10 := lt_of_lt_of_le
    (by exact_mod_cast (show 4 < ℓ from lt_of_lt_of_le (by decide) h.lower))
    (le_self_pow₀ h.base (by decide))
  calc
    _ ≤ 2 * (k:ℝ) * (width ℓ + width ℓ) :=
      mul_le_mul_of_nonneg_left (add_le_add_left h.coeff_error _) (by positivity)
    _ = (4*(k:ℝ)) / (ℓ:ℝ)^12 := by unfold width; ring
    _ < 1 := by
      rw [div_lt_iff₀ (by positivity), one_mul]
      calc
        _ ≤ 4 * (ℓ:ℝ)^2 := mul_le_mul_of_nonneg_left hk (by norm_num)
        _ < (ℓ:ℝ)^10 * (ℓ:ℝ)^2 := mul_lt_mul_of_pos_right h₄ (by positivity)
        _ = _ := by ring

/-- The concrete finite hypotheses yield all one-index inequalities. -/
theorem precision (h : Large ℓ) (hd₁ : (grid ℓ)^5 ≤ d) (hd₂ : d ≤ (grid ℓ)^7)
    (hk : (k:ℝ) ≤ (ℓ:ℝ)^2) :
    Precision (grid ℓ) (coeff ℓ) (radix ℓ) d (width ℓ) (dim ℓ) k := by
  have hH := grid_pos ℓ
  have hd₀ := (pow_pos hH 5).le.trans hd₁
  have hL : 1 ≤ (dilation ℓ:ℝ) :=
    by exact_mod_cast (show 1 ≤ dilation ℓ from dilation_pos ℓ)
  refine ⟨hH, ?_, one_le_radix _, ?_, h.span hd₂ hd₀ hk, ?_, h.energy_bound,
    by unfold width; positivity, h.narrow hk⟩
  · unfold coeff coarse
    positivity
  · unfold coeff coarse
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact hd₁.trans (le_mul_of_one_le_left hd₀ hL)
  · exact h.coeff_error.trans (div_le_self zero_le_one (one_le_pow₀ h.base))

end Large

#print axioms Large.mesh_step
#print axioms Large.precision

end
end GeoLabel
