import GeoLabelFit
import GeoLabelMesh
import MatrixLabelRounding

/-!
# Geometric observations on a rounded progression

These identities put the coordinates of Section 13 into the signed
integer-offset convention for the affine-comparison cost lemmas. All
scales sharing an index use one grid and one rounding parity. The X
observation is exactly the floor on the uniform mesh. The Y observation
is the clipped, centered mesh of the dilated X value.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel

noncomputable section

def samples (ℓ : ℕ) (x d : ℝ) : Grid :=
  ⟨x / grid ℓ + 1/2, d / grid ℓ⟩

def resolution (ℓ : ℕ) : ℕ := dilation ℓ * ℓ^12

def uniformFreq (ℓ : ℕ) (t : Fin (dim ℓ)) : ℝ :=
  resolution ℓ * (grid ℓ / coarse ℓ) / (radix ℓ)^(t.val+1)

def adaptiveFreq (ℓ : ℕ) (t : Fin (dim ℓ)) : ℝ :=
  coeff ℓ * grid ℓ / (radix ℓ)^(t.val+1)

def xObs (ℓ : ℕ) (x d : ℝ) (j : ℕ) (t : Fin (dim ℓ)) : ℤ :=
  (samples ℓ x d).cell (resolution ℓ) (uniformFreq ℓ t) j

def yObs (ℓ : ℕ) (x d : ℝ) (j : ℕ) (t : Fin (dim ℓ)) : Test ℓ → Prop :=
  yCell ℓ (center (adaptiveFreq ℓ t * (samples ℓ x d).ticks j))

def bit (ℓ : ℕ) (x d : ℝ) (j : ℕ) : ℤ :=
  (samples ℓ x d).parity j

abbrev GeoData (ℓ : ℕ) :=
  (Fin (dim ℓ) → ℤ) × (Fin (dim ℓ) → Test ℓ → Prop) × ℤ

def reading (ℓ : ℕ) (x d : ℝ) (j : ℕ) : GeoData ℓ :=
  (xObs ℓ x d j, yObs ℓ x d j, bit ℓ x d j)

variable {ℓ : ℕ}

theorem resolution_pos (h : 1 ≤ ℓ) : 0 < resolution ℓ :=
  Nat.mul_pos (dilation_pos _) (Nat.pow_pos h)

theorem mesh_eq (ℓ : ℕ) : mesh ℓ = 1 / (resolution ℓ : ℝ) := by
  simp [mesh, resolution]

theorem ticks_eq (ℓ : ℕ) (x d : ℝ) (j : ℕ) :
    (samples ℓ x d).ticks j = nearest ((x+j*d) / grid ℓ) := by
  simp only [Grid.ticks, samples, nearest, Int.cast_natCast, add_div, mul_div_assoc]
  congr 1
  ring

theorem bit_eq (ℓ : ℕ) (x d : ℝ) (j : ℕ) :
    bit ℓ x d j = nearest ((x+j*d) / grid ℓ) % 2 := by
  rw [bit, Grid.parity, ticks_eq]

theorem xObs_eq (h : 1 ≤ ℓ) (x d : ℝ) (j : ℕ) (t : Fin (dim ℓ)) :
    xObs ℓ x d j t =
    ⌊(resolution ℓ:ℝ) * Int.fract
      (gridRound (grid ℓ) (x+j*d) / (coarse ℓ * (radix ℓ)^(t.val+1)))⌋ := by
  rw [bin_fract _ (resolution_pos h), xObs, Grid.cell, ticks_eq]
  unfold uniformFreq gridRound
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf

theorem yObs_eq (ℓ : ℕ) (x d : ℝ) (j : ℕ) (t : Fin (dim ℓ)) :
    yObs ℓ x d j t = yCell ℓ (Y (grid ℓ) (coeff ℓ) (radix ℓ) x d j t) := by
  rw [yObs, ticks_eq]
  unfold Y phase gridRound adaptiveFreq
  ring_nf

/-- Constant ticks force identical geometric observations. -/
theorem reading_eq_of_ticks {x d : ℝ} {i j : ℕ}
    (h : (samples ℓ x d).ticks i = (samples ℓ x d).ticks j) :
    reading ℓ x d i = reading ℓ x d j := by
  unfold reading
  have hx : xObs ℓ x d i = xObs ℓ x d j := by
    funext t
    rw [xObs, xObs, Grid.cell, Grid.cell, h]
  have hy : yObs ℓ x d i = yObs ℓ x d j := by
    funext t
    rw [yObs, yObs, h]
  rw [hx, hy, bit, bit, Grid.parity, Grid.parity, h]

theorem Large.uniformFreq_le (h : Large ℓ) (t : Fin (dim ℓ)) :
    |uniformFreq ℓ t| ≤ 1 := by
  have hg : 0 < grid ℓ / coarse ℓ := div_pos (grid_pos _) (pow_pos (grid_pos _) 5)
  have hr : 0 < (resolution ℓ:ℝ) :=
    by exact_mod_cast resolution_pos (by exact_mod_cast h.base : 1 ≤ ℓ)
  have h₁ := h.mesh_step
  rw [mesh_eq, le_div_iff₀' hr] at h₁
  have h₂ : 1 ≤ (radix ℓ)^(t.val+1) := one_le_pow₀ (one_le_radix _)
  have h₀ : 0 ≤ (resolution ℓ:ℝ) * (grid ℓ / coarse ℓ) := (mul_pos hr hg).le
  unfold uniformFreq
  rw [abs_of_nonneg (div_nonneg h₀ (zero_le_one.trans h₂))]
  exact (div_le_self h₀ h₂).trans h₁

theorem Large.adaptiveFreq_le (h : Large ℓ) (t : Fin (dim ℓ)) :
    |adaptiveFreq ℓ t| ≤ 1 := by
  have h₀ : 0 ≤ coeff ℓ * grid ℓ :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_pos (grid_pos _) 5).le) (grid_pos _).le
  have h₂ : 1 ≤ (radix ℓ)^(t.val+1) := one_le_pow₀ (one_le_radix _)
  unfold adaptiveFreq
  rw [abs_of_nonneg (div_nonneg h₀ (zero_le_one.trans h₂))]
  exact (div_le_self h₀ h₂).trans
    (h.coeff_error.trans (div_le_self zero_le_one (one_le_pow₀ h.base)))

#print axioms xObs_eq
#print axioms yObs_eq
#print axioms Large.uniformFreq_le
#print axioms Large.adaptiveFreq_le

end
end GeoLabel
