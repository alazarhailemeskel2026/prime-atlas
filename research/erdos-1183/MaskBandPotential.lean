import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two finite bounds for the accumulated band loss

The upper tail m grows on every move. The potential 2 log₂ m pays
for light moves. At a critical move at support size z, m is at most
.012 z before and at least .988 z after. Also .999 z is at most the
cap on the logarithm of the ideal count. Thus both 13 (log₂ m)^2 and
8 min(m,cap) increase by enough to pay for the change of band.

The first bound controls the final step loss in terms of the final
support. The second shows directly that the band stays above L^.975
under the ideal count bound L^.0005, with no limiting argument.
-/

set_option autoImplicit false
noncomputable section

namespace MaskInduction.Band

def lg (n : ℕ) := Real.logb 2 (n : ℝ)

def cap (k : ℕ) : ℝ := 0.0005 * k

variable {m n z j l j₀ k : ℕ}

theorem lg_mono (hm : 0 < m) (hle : m ≤ n) : lg m ≤ lg n :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hle)

theorem lg_nonneg (hm : 0 < m) : 0 ≤ lg m :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ m from hm))

theorem lg_le (hm : 0 < m) : lg m ≤ (m : ℝ) := by
  rw [lg, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr hm), Real.rpow_natCast]
  exact_mod_cast (show m ≤ 2^m from Nat.lt_two_pow_self.le)

theorem lg_twice (hm : 0 < m) : lg (2*m) = 1 + lg m := by
  rw [lg, Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num)
    (Nat.cast_pos.mpr hm).ne', Real.logb_self_eq_one (by norm_num)]
  rfl

theorem dyadic (k : ℕ) (v : ℝ) :
    ((2^k:ℕ):ℝ)^v = (2:ℝ)^(v*(k:ℝ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num), mul_comm v]

theorem dyadic_le {v : ℝ} :
    ((2^k:ℕ):ℝ)^v ≤ (2:ℝ)^j ↔ v * (k:ℝ) ≤ (j:ℝ) := by
  rw [dyadic, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff (by norm_num)]

theorem lg_cap (hm : 0 < m) (hs : (m:ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ)) :
    lg m ≤ cap k := by
  rw [lg, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr hm)]
  rwa [dyadic] at hs

theorem log_ratio (a b : ℕ) :
    Real.logb 2 ((2:ℝ)^a / (2:ℝ)^b) = (a:ℝ) - b := by
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_one]

/-- The accumulated loss is the difference of dyadic exponents. -/
structure Loss (k j₀ j m : ℕ) : Prop where
  square : (j₀:ℝ) - j ≤ 2 * lg m + 13 * (lg m)^2
  linear : (j₀:ℝ) - j ≤ 2 * lg m + 8 * min (m:ℝ) (cap k)

theorem Loss.start (k j₀ : ℕ) (hm : 0 < m) : Loss k j₀ j₀ m := by
  have h₁ := lg_nonneg hm
  have h₂ : 0 ≤ cap k := by unfold cap; positivity
  have h₃ := le_min (Nat.cast_nonneg (α := ℝ) m) h₂
  constructor <;> rw [sub_self] <;> positivity

theorem Loss.light (h : Loss k j₀ j m) (hm : 0 < m) (hmn : m ≤ n)
    (hcost : (j:ℝ) - l ≤ 2 * (lg n - lg m)) : Loss k j₀ l n := by
  have hsq := pow_le_pow_left₀ (lg_nonneg hm) (lg_mono hm hmn) 2
  have hmin : min (m:ℝ) (cap k) ≤ min (n:ℝ) (cap k) :=
    min_le_min (Nat.cast_le.mpr hmn) le_rfl
  constructor
  · linarith only [h.square,hcost,hsq]
  · linarith only [h.linear,hcost,hmin]

theorem Loss.critical (h : Loss k j₀ j m) (hm : 0 < m)
    (hbefore : 1000*m ≤ 12*z) (hafter : 988*z ≤ 1000*n)
    (hcap : 999*(z:ℝ) ≤ 1000 * cap k)
    (hcost : (j:ℝ) - l ≤ 6 * lg z + 1) : Loss k j₀ l n := by
  have hz : 0 < z := by omega
  have hn : 0 < n := by omega
  have hmn : 2*m ≤ n := by omega
  have hd : 1 + lg m ≤ lg n := by
    rw [← lg_twice hm]
    exact lg_mono (by omega) hmn
  have he : lg z ≤ 1 + lg n := by
    rw [← lg_twice hn]
    exact lg_mono hz (by omega)
  have hzero := lg_nonneg hm
  constructor
  · have hsq : lg n ≤ (lg n)^2 - (lg m)^2 := by
      have hmul := mul_nonneg (sub_nonneg.mpr hd)
        (show 0 ≤ lg n + lg m by linarith only [hd,hzero])
      nlinarith only [hmul,hzero]
    linarith only [h.square,hcost,he,hd,hzero,hsq]
  have hb : 1000*(m:ℝ) ≤ 12*(z:ℝ) := by exact_mod_cast hbefore
  have ha : 988*(z:ℝ) ≤ 1000*min (n:ℝ) (cap k) := by
    rcases le_total (n:ℝ) (cap k) with hle | hle
    · rw [min_eq_left hle]
      exact_mod_cast hafter
    rw [min_eq_right hle]
    linarith only [hcap,Nat.cast_nonneg (α := ℝ) z]
  have h₁ : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z from hz)
  linarith only [h.linear,hcost,lg_le hz,ha,hb,min_le_left (m:ℝ) (cap k),hd,h₁]

theorem Loss.high (h : Loss k j₀ j m) (hstart : 0.98 * (k:ℝ) ≤ j₀)
    (hm : lg m ≤ cap k) : 0.975 * (k:ℝ) ≤ j := by
  have h₁ := h.linear
  have h₂ := min_le_right (m:ℝ) (cap k)
  unfold cap at h₁ h₂ hm
  linarith only [h₁,h₂,hstart,hm]

theorem Loss.log_sq (h : Loss k j₀ j m) (hm : 0 < m) (hz : m ≤ z) :
    Real.logb 2 ((2:ℝ)^j₀ / (2:ℝ)^j) ≤ 15 * Real.logb 2 (2 + (z:ℝ))^2 := by
  rw [log_ratio]
  have h₁ : 1 ≤ Real.logb 2 (2 + (z:ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₂ : lg m ≤ Real.logb 2 (2 + (z:ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hm)
      ((Nat.cast_le.mpr hz).trans (le_add_of_nonneg_left (by norm_num)))
  have h₃ := pow_le_pow_left₀ (lg_nonneg hm) h₂ 2
  have h₄ := le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)
  linarith only [h.square,h₂,h₃,h₄]

#print axioms Loss.light
#print axioms Loss.critical
#print axioms Loss.high
#print axioms Loss.log_sq
end MaskInduction.Band
