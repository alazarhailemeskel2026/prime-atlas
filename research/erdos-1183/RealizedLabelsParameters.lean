import ForcedWordScales
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous dimension choices for the finite pilot

Fix the sparsity coefficient, spacing ratio and auxiliary grid before
choosing the forcing law. For each positive ε the two small scale
coefficients and one even matrix side length can be chosen together.
The remaining estimates in this module are independent of the length
of any experiment and of the forcing multiplier chosen afterwards.
-/

set_option autoImplicit false
open Filter
noncomputable section

namespace RealizedLabels

def ρ : ℝ := 4/5
def b : ℝ := ρ / 10^6
def ratio : ℝ := 10^12 / b
def gridSize : ℕ := ⌈(10:ℝ)^6 * ratio⌉₊

theorem rho_pos : 0 < ρ := by norm_num [ρ]
theorem rho_unit : ρ ≤ 1 := by norm_num [ρ]
theorem b_pos : 0 < b := by norm_num [b, ρ]
theorem ratio_large : 8 ≤ ratio := by norm_num [ratio, b, ρ]
theorem grid_large : (10:ℝ)^6 * ratio ≤ gridSize := Nat.le_ceil _
theorem grid_room : 4 * ratio ≤ gridSize := by
  linarith only [grid_large, ratio_large]
theorem grid_nine : 9 ≤ gridSize := by
  have h : (9:ℝ) ≤ gridSize := by linarith only [grid_room, ratio_large]
  exact_mod_cast h

structure Dimensions (ε : ℝ) where
  α : ℝ
  c : ℝ
  s : ℕ
  α_pos : 0 < α
  α_lt : α < 1/100000
  α_small : α < ε/10
  c_pos : 0 < c
  c_lt : c < α/1000
  side : 10 ≤ s
  even : Even s
  large : 512 < s*(c*ρ)

theorem dimensions {ε : ℝ} (hε : 0 < ε) : Nonempty (Dimensions ε) := by
  let α : ℝ := min (1/1000000) (ε/20)
  have ha : 0 < α := lt_min (by norm_num) (by positivity)
  have ha' : α < 1/100000 := (min_le_left _ _).trans_lt (by norm_num)
  have he : α < ε/10 := (min_le_right _ _).trans_lt (by linarith)
  let c := α/2000
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < α/1000 := by unfold c; linarith
  have hp : 0 < c*ρ := mul_pos hc rho_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (512/(c*ρ))
  let s := 2 * max 5 n
  have hsn : n ≤ s := by unfold s; omega
  refine ⟨⟨α,c,s,ha,ha',he,hc,hc',by unfold s; omega,⟨max 5 n,two_mul _⟩,?_⟩⟩
  exact ((div_lt_iff₀ hp).mp hn).trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hsn) hp.le)

namespace Dimensions

variable {ε : ℝ} (D : Dimensions ε)

def lower : ℝ := b * D.c
def matrixRate : ℝ := 4 * D.c / D.s

theorem α_half : D.α ≤ 1/2 := by linarith only [D.α_lt]
theorem twice : 2*D.α ≤ ε := by linarith only [D.α_small,D.α_pos]
theorem c_bound : D.c ≤ 1/100000000 := by linarith only [D.α_lt,D.c_lt]
theorem c_small : D.c ≤ 1/1000 := by linarith only [D.c_bound]
theorem lower_pos : 0 < D.lower := mul_pos b_pos D.c_pos
theorem lower_le : D.lower ≤ D.α/2 := by
  unfold lower b ρ
  linarith only [D.c_lt,D.α_pos]
theorem side_pos : 0 < D.s := lt_of_lt_of_le (by decide : 0 < 10) D.side
theorem matrixRate_pos : 0 < D.matrixRate := by
  exact div_pos (mul_pos (by norm_num) D.c_pos) (Nat.cast_pos.mpr D.side_pos)

theorem matrix_identity : 2*(D.s:ℝ)*D.matrixRate = 8*D.c := by
  have hs : (D.s:ℝ) ≠ 0 := (Nat.cast_pos.mpr D.side_pos).ne'
  unfold matrixRate
  field_simp; ring

theorem completion : 10000 * (2*(D.s:ℝ)*D.matrixRate + 144002) ≤ ratio := by
  rw [D.matrix_identity]
  have h : (10:ℝ)^12 ≤ ratio := by norm_num [ratio,b,ρ]
  linarith only [h,D.c_bound]

theorem sparse : D.lower < D.c*ρ/3200 := by
  unfold lower b ρ
  linarith only [D.c_pos]

end Dimensions

theorem ratio_band (m : ℕ) : (m:ℝ)/ratio ≤ ρ*m/4 := by
  rw [div_le_iff₀ (by have := ratio_large; linarith : 0 < ratio)]
  norm_num [ρ,ratio,b]; linarith only [Nat.cast_nonneg (α := ℝ) m]

/-- The natural and real conventions for the future cutoff coincide. -/
theorem edge_eq (c : ForcedWord.Config) (m : ℕ) :
    c.U m = m + ⌈Real.logb 2 m⌉₊ + c.shift := by
  have he := Real.natCeil_logb_natCast 2 m
  rw [Nat.cast_ofNat] at he
  simp only [ForcedWord.Config.U, ForcedWord.edge, he]

#print axioms grid_nine
#print axioms dimensions
#print axioms Dimensions.completion
#print axioms Dimensions.sparse
#print axioms ratio_band
#print axioms edge_eq

end RealizedLabels
