import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit arithmetic for the deterministic sparse induction

Use X = n^(1/1000). The block size is between X^120 and 2X^120,
the price is X^200 and the charge threshold is X^250. Assuming
X ≥ 16, D⁴ ≤ X and G ≥ X^800, the four error terms together fit
inside the saving C G/(4X²). This calculation is an inequality on
real numbers and uses no limiting notation.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty

structure Scale (X D G k : ℝ) : Prop where
  large : 16 ≤ X
  width : 1 ≤ D
  thin : D^4 ≤ X
  size : X^800 ≤ G
  lo : X^120 ≤ k
  hi : k ≤ 2 * X^120

namespace Scale

variable {X D G k W N C M : ℝ} (h : Scale X D G k)
include h

theorem one : 1 ≤ X := le_trans (by norm_num) h.large
theorem pos : 0 < X := zero_lt_one.trans_le h.one
theorem dpos : 0 < D := zero_lt_one.trans_le h.width
theorem d_le : D ≤ X := (le_self_pow₀ h.width (by decide : (4 : ℕ) ≠ 0)).trans h.thin
theorem gpos : 0 < G := (pow_pos h.pos _).trans_le h.size
theorem kpos : 0 < k := (pow_pos h.pos _).trans_le h.lo

theorem ceiling : 1 + (k + 2 * D) * X^250 ≤ X^400 := by
  have hx := h.pos
  have hd : D ≤ X^120 := h.d_le.trans (le_self_pow₀ h.one (by decide))
  have h₁ : 1 ≤ X^370 := one_le_pow₀ h.one
  calc
    _ ≤ X^370 + (2 * X^120 + 2 * X^120) * X^250 := by
        have hk := h.hi
        gcongr
    _ = 5 * X^370 := by ring
    _ ≤ X * X^370 := mul_le_mul_of_nonneg_right
      ((show (5 : ℝ) ≤ 16 by norm_num).trans h.large) (pow_nonneg hx.le _)
    _ = X^371 := by ring
    _ ≤ X^400 := pow_le_pow_right₀ h.one (by decide)

theorem atom_cost :
    D^2 * G / X^250 ≤ G / X^200 := by
  have hx := h.pos
  have hg := h.gpos
  have hd : D^2 ≤ X^50 :=
    (pow_le_pow_left₀ h.dpos.le h.d_le 2).trans (pow_le_pow_right₀ h.one (by decide))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ X^50 * G * X^200 := by gcongr
    _ = _ := by ring

theorem endpoint_cost : D ≤ G / X^200 := by
  rw [le_div_iff₀ (pow_pos h.pos _)]
  calc
    _ ≤ X * X^200 := mul_le_mul_of_nonneg_right h.d_le (pow_nonneg h.pos.le _)
    _ = X^201 := by ring
    _ ≤ X^800 := pow_le_pow_right₀ h.one (by decide)
    _ ≤ _ := h.size

theorem loss :
    (G / X^200 + 2 * (D^2 * G / X^250 + 2 * D)) * k * D ≤ 14 * G / X^79 := by
  have hx := h.pos
  have hg := h.gpos
  have hk := h.kpos
  have hd := h.dpos
  have h₁ : G / X^200 + 2 * (D^2 * G / X^250 + 2 * D) ≤ 7 * G / X^200 := by
    calc
      _ ≤ G / X^200 + 2 * (G / X^200 + 2 * (G / X^200)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add h.atom_cost (mul_le_mul_of_nonneg_left h.endpoint_cost zero_le_two)) zero_le_two)
      _ = _ := by ring
  calc
    _ ≤ (7 * G / X^200) * (2 * X^120) * X := by
      have h₂ := h.hi
      have h₃ := h.d_le
      gcongr
    _ = _ := by field_simp; ring

theorem count :
    (G / k + 1) * (4 * D ^ 9) ≤ 8 * G / X^111 := by
  have hx := h.pos
  have hg := h.gpos
  have hd := h.dpos
  have h₁ : 1 ≤ G / X^120 := by
    rw [le_div_iff₀ (pow_pos hx _), one_mul]
    exact (pow_le_pow_right₀ h.one (by decide : (120 : ℕ) ≤ 800)).trans h.size
  have h₂ := div_le_div_of_nonneg_left hg.le (pow_pos hx 120) h.lo
  have h₃ := pow_le_pow_left₀ hd.le h.d_le 9
  calc
    _ ≤ (G / X^120 + G / X^120) * (4 * X ^ 9) := by gcongr
    _ = _ := by field_simp; ring

theorem penalty_error (hn : N ≤ 8 * G / X^111) :
    N * (X^80 * (2 * D)) ≤ 16 * G / X^30 := by
  have hx := h.pos
  have hg := h.gpos
  have hd := h.dpos
  have h₁ := h.d_le
  calc
    _ ≤ (8 * G / X^111) * (X^80 * (2 * X)) := by gcongr
    _ = _ := by field_simp; ring

theorem short_error (hn : N ≤ 8 * G / X^111) :
    N * (D^2 * X^60) ≤ 8 * G / X^49 := by
  have hx := h.pos
  have hg := h.gpos
  have hd := h.dpos
  have h₁ := h.d_le
  calc
    _ ≤ (8 * G / X^111) * (X^2 * X^60) := by gcongr
    _ = _ := by field_simp

theorem linear_error (hn : N ≤ 8 * G / X^111) (hw : W ≤ G) (hc : 0 ≤ C) :
    D * (2 * C / X^6) * (N + 2 * D^3 * W) ≤ 20 * C * G / X^5 := by
  have hx := h.pos
  have hg := h.gpos
  have hd := h.dpos
  have hn' : N ≤ 8 * G := hn.trans (div_le_self (by positivity) (one_le_pow₀ h.one))
  have he : D * (N + 2 * D^3 * W) ≤ 10 * X * G := by
    calc
      _ ≤ D * (8 * G + 2 * D^3 * G) := by gcongr
      _ = 8 * D * G + 2 * D^4 * G := by ring
      _ ≤ 8 * X * G + 2 * X * G := by
        have h₁ := h.d_le
        have h₂ := h.thin
        gcongr
      _ = _ := by ring
  rw [mul_comm D, mul_assoc]
  calc
    _ ≤ (2 * C / X^6) * (10 * X * G) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp; ring

theorem allowance (hc : 0 ≤ C) : 58 * C * G / X^5 ≤ C / (4 * X^2) * G := by
  have hx := h.pos
  have hg := h.gpos
  have h₁ : (232 : ℝ) ≤ X^3 :=
    le_trans (by norm_num : (232 : ℝ) ≤ 16^3) (pow_le_pow_left₀ (by norm_num) h.large _)
  calc
    _ = 232 * (C * G / (4 * X^5)) := by ring
    _ ≤ X^3 * (C * G / (4 * X^5)) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by field_simp

theorem absorb (hn : N ≤ 8 * G / X^111) (hw : W ≤ G)
    (hc : 1 ≤ C) (hm : 0 ≤ M) (hmc : M ≤ C) :
    14 * G / X^79 + (M * (W + N * (X^80 * (2 * D))) +
      D * (2 * C / X^6) * (N + 2 * D^3 * W) + N * (D^2 * X^60)) ≤
      (M + C / (4 * X^2)) * G := by
  have hx := h.pos
  have hg := h.gpos
  have hc' := zero_lt_one.trans_le hc
  have h₁ : 14 * G / X^79 ≤ 14 * C * G / X^5 := by
    have ha : 14 ≤ 14 * C := le_mul_of_one_le_right (by norm_num) hc
    have hb := pow_le_pow_right₀ h.one (by decide : (5 : ℕ) ≤ 79)
    gcongr
  have h₂ : M * (W + N * (X^80 * (2 * D))) ≤ M * G + 16 * C * G / X^5 := by
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left hw hm) ?_
    calc
      _ ≤ C * (16 * G / X^30) := by
        exact (mul_le_mul_of_nonneg_left (h.penalty_error hn) hm).trans
          (mul_le_mul_of_nonneg_right hmc (by positivity))
      _ = 16 * C * G / X^30 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h.one (by decide))
  have h₃ := h.linear_error hn hw hc'.le
  have h₄ : N * (D^2 * X^60) ≤ 8 * C * G / X^5 := by
    refine (h.short_error hn).trans ?_
    have ha : 8 ≤ 8 * C := le_mul_of_one_le_right (by norm_num) hc
    have hb := pow_le_pow_right₀ h.one (by decide : (5 : ℕ) ≤ 49)
    gcongr
  refine (add_le_add h₁ (add_le_add (add_le_add h₂ h₃) h₄)).trans ?_
  calc
    _ = M * G + 58 * C * G / X^5 := by ring
    _ ≤ M * G + C / (4 * X^2) * G := add_le_add le_rfl (h.allowance hc'.le)
    _ = _ := by ring

end Scale

#print axioms Scale.ceiling
#print axioms Scale.loss
#print axioms Scale.count
#print axioms Scale.absorb
end SparsePenalty
