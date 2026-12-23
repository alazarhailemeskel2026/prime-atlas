import LabelPrefixGroup
import GeoLabelRates
import ForcedWordStage

/-!
# Data for the four-label counts

An ordered slow record needs only a small amount of metadata beyond
its length and letters. The bounds below keep the exponent 0.28 by
using the two elementary logarithm inequalities separately. They hold
up to the full horizon and, for projected letters, the early horizon.
-/

set_option autoImplicit false
open Finset GeoLabel Real
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V W X δ : Type} {N i m : ℕ} {K : Keys L V N}
  {F : Family K W X} {c : ForcedWord.Config} {D : W → Prop} {tag : W → δ}

structure Frame (F : Family K W X) (D : W → Prop) (tag : W → δ)
    (c : ForcedWord.Config) (m : ℕ) : Prop where
  short : ∀ w, D w → F.len w ≤ m
  ordinary : ∀ a, D (F.base a) → c.ordinary m (F.start a) (F.step a) (F.len (F.base a))
  span : ∀ a, D (F.base a) → ((F.len (F.base a):ℝ)-1) * F.step a < (2:ℝ)^(c.U m)
  cost : Bits D tag (3080 * (m:ℝ)^(0.28:ℝ))
  recover : ∀ w, D w → ∀ v, D v → F.len w = F.len v → tag w = tag v →
    (∀ z < F.len w, F.letter w z = F.letter v z) → w = v

namespace Frame

theorem restrict (B : Frame F D tag c m) {D' : W → Prop} (h : ∀ w, D' w → D w) :
    Frame F D' tag c m where
  short _ hw := B.short _ (h _ hw)
  ordinary _ hw := B.ordinary _ (h _ hw)
  span _ hw := B.span _ (h _ hw)
  cost := B.cost.restrict h
  recover _ hw _ hv := B.recover _ (h _ hw) _ (h _ hv)

theorem tiny (hm : 1 ≤ m) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    recordBits m A B ≤
      (200*A+40000*B) * (m:ℝ)^(0.28:ℝ) := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le h₁
  have hl := log_power hp
  have hu : (m:ℝ)^(0.25:ℝ) * logb 2 m ≤ 200 * (m:ℝ)^(0.28:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ (m:ℝ)^(0.25:ℝ))).trans
    rw [mul_left_comm, ← rpow_add hp]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h₁ (by norm_num)) (by norm_num)
  have hv : (logb 2 m)^2 ≤ 40000 * (m:ℝ)^(0.28:ℝ) := by
    apply (pow_le_pow_left₀ (logb_nonneg (by norm_num) h₁) hl 2).trans
    rw [mul_pow, sq ((m:ℝ)^(0.01:ℝ)), ← rpow_add hp]
    exact mul_le_mul (by norm_num) (rpow_le_rpow_of_exponent_le h₁ (by norm_num))
      (by positivity) (by norm_num)
  unfold recordBits
  linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

theorem log_bound (hi : 2^i ≤ m) : (i:ℝ) ≤ 1 * logb 2 m := by
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<2^i) (by exact_mod_cast hi : (2:ℝ)^i ≤ m)
  rw [one_mul]
  rwa [logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at h

theorem phase_bound (hm : 1 ≤ m)
    (hi : ((2^i:ℕ):ℝ) ≤ (m:ℝ)^(0.76:ℝ)) :
    (i:ℝ) ≤ 0.76 * logb 2 m := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<2^i) (by exact_mod_cast hi : (2:ℝ)^i ≤ (m:ℝ)^(0.76:ℝ))
  rwa [logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),
    mul_one,logb_rpow_eq_mul_logb_of_pos hp] at h

#print axioms tiny
#print axioms log_bound
#print axioms phase_bound
end Frame
end LabelPrefix
