import MarkerRealCosts
import ForcedWordScales

/-!
# Uniform polynomial overheads and edge estimates

Every finite geometric and matrix code also carries order data. Six
integer parameters suffice for a subsegment, an anchor and two special
positions. This file collects all logarithmic terms into a single
O(m^0.30) quantity. The dyadic edge contributes O(m^0.75) uniformly
once m is large in terms of the fixed shift.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {s k T n m U : ℕ}

def metadata (m : ℕ) := (18:ℝ) * logb 2 m

def futureRate (s m : ℕ) := ((3 + Charge.exponent s : ℕ):ℝ) * logb 2 m

def tailRate (m : ℕ) := ((619 * cap m^2:ℕ):ℝ) * logb 2 m

def overhead (s m n : ℕ) :=
  metadata m + ((n:ℝ) * Charge.rate s m + futureRate s m + tailRate m)

def feeConstant (s : ℕ) := 200 * (3 * (Charge.exponent s:ℝ) + 5600)

theorem fee_pos (s : ℕ) : 0 < feeConstant s := by unfold feeConstant; positivity

theorem future_poly (s : ℕ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (hn : n ≤ m^2) :
    (n+1)*(futurePrice s k+1) ≤ m^(3+Charge.exponent s) := by
  have ha : n+1 ≤ m^3 := by
    have hb : 1 ≤ m^2 := one_le_pow₀ (by omega)
    have hc := Nat.mul_le_mul_left (m^2) hm
    rw [pow_succ]
    omega
  have hb : futurePrice s k+1 ≤ Charge.bundle s k T := by unfold Charge.bundle; omega
  rw [pow_add]
  exact Nat.mul_le_mul ha (hb.trans (Charge.basic s hm hk ht))

theorem metadata_nonneg (hm : 1 ≤ m) : 0 ≤ metadata m :=
  mul_nonneg (by norm_num) (logb_nonneg (by norm_num) (by exact_mod_cast hm))

theorem overhead_bound (s : ℕ) (hm : 1 ≤ m) (hn : (n:ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ)) :
    overhead s m n ≤ feeConstant s * (m:ℝ)^(0.30:ℝ) := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl := logb_nonneg (by norm_num : (1:ℝ) < 2) h1
  have he := one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.25)
  have hs : 0 ≤ (Charge.exponent s:ℝ) := Nat.cast_nonneg _
  have eq : overhead s m n =
      (18+(n:ℝ)*Charge.exponent s+(3+(Charge.exponent s:ℝ))+619*(cap m:ℝ)^2) * logb 2 m := by
    unfold overhead metadata Charge.rate futureRate tailRate
    push_cast
    ring
  have hh : (18+(n:ℝ)*Charge.exponent s+(3+(Charge.exponent s:ℝ))+619*(cap m:ℝ)^2) ≤
      (3*(Charge.exponent s:ℝ)+5600) * (m:ℝ)^(0.25:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hn hs,
      mul_le_mul_of_nonneg_left he hs, cap_sq hm, he]
  rw [eq]
  apply (mul_le_mul_of_nonneg_right hh hl).trans
  have ht := row_bits (A:=3*(Charge.exponent s:ℝ)+5600) (B:=0) hm
    (by positivity) le_rfl
  simpa only [recordBits,feeConstant,zero_mul,mul_zero,add_zero] using ht

theorem clog_estimate (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 201 * (m:ℝ)^(3/4:ℝ) := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le h1
  have hc := Nat.le_ceil (logb 2 m)
  have hz : (m:ℝ) ≤ (2:ℝ)^⌈logb 2 m⌉₊ := by
    have hv := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc
    rwa [rpow_natCast,rpow_logb (by norm_num) (by norm_num) hp] at hv
  have hn := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (show m ≤ 2^⌈logb 2 m⌉₊ by exact_mod_cast hz)
  apply (Nat.cast_le.mpr hn).trans
  apply (Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ) < 2) h1)).le.trans
  linarith only [log_power hp,rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.01:ℝ) ≤ 3/4),
    one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 3/4)]

structure Window (m U : ℕ) : Prop where
  low : m ≤ U
  high : U ≤ 2*m
  error : (U:ℝ) ≤ m + 202*(m:ℝ)^(3/4:ℝ)

theorem Window.edge {shift : ℕ} (hm : 202^4 ≤ m) (hs : shift^4 ≤ m) :
    Window m (ForcedWord.edge shift m) := by
  have h1 : 1 ≤ m := by omega
  have h1' : 1 ≤ (m:ℝ) := by exact_mod_cast h1
  have hp := zero_lt_one.trans_le h1'
  have quarter (x : ℝ) (hx : 0 ≤ x) (hx' : x^4 ≤ m) : x ≤ (m:ℝ)^(1/4:ℝ) := by
    have ht := rpow_le_rpow (by positivity) hx' (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [← rpow_natCast_mul hx,show ((4:ℕ):ℝ)*(1/4) = 1 by norm_num,rpow_one] at ht
  have hh : (shift:ℝ) ≤ (m:ℝ)^(3/4:ℝ) :=
    (quarter shift (by positivity) (by exact_mod_cast hs)).trans
      (rpow_le_rpow_of_exponent_le h1' (by norm_num))
  have hu : (ForcedWord.edge shift m:ℝ) ≤ m + 202*(m:ℝ)^(3/4:ℝ) := by
    unfold ForcedWord.edge
    push_cast
    linarith only [clog_estimate h1,hh]
  refine ⟨by unfold ForcedWord.edge; omega,?_,hu⟩
  have hv := mul_le_mul_of_nonneg_right (quarter 202 (by norm_num) (by exact_mod_cast hm))
    (by positivity : 0 ≤ (m:ℝ)^(3/4:ℝ))
  rw [← rpow_add hp, show (1:ℝ)/4 + 3/4 = 1 by norm_num, rpow_one] at hv
  exact_mod_cast (show (ForcedWord.edge shift m:ℝ) ≤ 2*m by linarith)

#print axioms future_poly
#print axioms overhead_bound
#print axioms Window.edge

end MarkerReal
end