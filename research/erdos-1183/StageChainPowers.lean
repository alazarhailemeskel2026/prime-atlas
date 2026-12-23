import LocalDeletionScales

/-!
# Uniform numerical estimates for the deferral induction

Use n for the stage size, B=n² for the local row cutoff, K=ceil(n^1.5)
for the direct support threshold, and a=exp(n^(-1/4)) for the growth
weight per site. For local rows m*n^(-1/4) is at most m^0.875. For
external individual rows the cost of removing every earlier block is
at most exp(2*m^0.75). External list rows may start right at n, so their
cost uses exp(2*m^1.5) and their larger incidence saving.

The estimates here are independent of the plan or its ambient size.
-/

set_option autoImplicit false
open Finset Filter Real
open LocalDeletion.Marker.Scale (dominate dominate_const damp step step_nonneg)
open scoped Classical Topology
noncomputable section
namespace StageChain
namespace Powers

def cutoff (n : ℕ) := ⌈(n : ℝ) ^ (1.5 : ℝ)⌉₊
def factor (n : ℕ) := exp ((n : ℝ) ^ (-0.25 : ℝ))
def rate (s : ℕ) := exp (-((s : ℝ) ^ (0.9 : ℝ)))
def fast (s : ℕ) := exp (-((s : ℝ) ^ (2.8 : ℝ)))
def rebate (n : ℕ) := exp (-((n : ℝ) ^ (0.8 : ℝ)))
def late (n : ℕ) := exp (-((n : ℝ) ^ (1.2 : ℝ)))
def single (s : ℕ) := (2:ℝ) ^ (-((s:ℝ) ^ (0.89 : ℝ)))

theorem factor_one (n : ℕ) : 1 ≤ factor n :=
  Real.one_le_exp_iff.mpr (rpow_nonneg (Nat.cast_nonneg _) _)

theorem cutoff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cutoff n :=
  Nat.ceil_pos.mpr (rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)

theorem cutoff_le {n : ℕ} (hn : 1 ≤ n) : cutoff n ≤ n^2 := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

theorem log_two_le_one : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem rate_single {s : ℕ} (hs : 1 ≤ s) : rate s ≤ single s := by
  rw [rate,single,rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp,mul_neg]
  exact neg_le_neg ((mul_le_of_le_one_left (rpow_nonneg (Nat.cast_nonneg _) _) log_two_le_one).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) (by norm_num)))

theorem fast_rate {s : ℕ} (hs : 1 ≤ s) : fast s ≤ rate s :=
  exp_le_exp.mpr (neg_le_neg (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hs) (by norm_num)))

theorem rebate_mono {n s : ℕ} (h : n ≤ s) : rebate s ≤ rebate n :=
  exp_le_exp.mpr (neg_le_neg (rpow_le_rpow
    (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num)))

theorem local_factor {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (h : s ≤ n^2) :
    factor n ^ s ≤ exp ((s:ℝ) ^ (0.875:ℝ)) := by
  have hx : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hy : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : (s:ℝ) ^ (0.125:ℝ) ≤ (n:ℝ) ^ (0.25:ℝ) := by
    have hh : (s:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast h
    refine (rpow_le_rpow hx.le hh (by norm_num : (0:ℝ) ≤ 0.125)).trans_eq ?_
    rw [← rpow_natCast_mul hy.le]
    norm_num
  rw [factor,← exp_nat_mul,exp_le_exp,rpow_neg hy.le,← div_eq_mul_inv,div_le_iff₀
    (rpow_pos_of_pos hy _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [← rpow_add hx,show (0.875:ℝ) + 0.125 = 1 by norm_num,rpow_one]

theorem terminal_factor {n : ℕ} (hn : 1 ≤ n) :
    (2 * factor n) ^ cutoff n ≤ exp (4 * (n:ℝ) ^ (1.5:ℝ)) := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ) ^ (-0.25:ℝ) ≤ 1 :=
    (rpow_le_rpow_of_exponent_le hx (by norm_num : (-0.25:ℝ) ≤ 0)).trans_eq (rpow_zero _)
  have hk : (cutoff n : ℝ) ≤ 2 * (n:ℝ) ^ (1.5:ℝ) := by
    have h1 : 1 ≤ (n:ℝ) ^ (1.5:ℝ) := one_le_rpow hx (by norm_num)
    have h2 : (cutoff n : ℝ) < (n:ℝ) ^ (1.5:ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have htwo : (2:ℝ) ≤ exp 1 :=
    (exp_log (by norm_num : (0:ℝ)<2)).symm.le.trans (exp_le_exp.mpr log_two_le_one)
  have ha : 2 * factor n ≤ exp (1 + 1) := by
    rw [exp_add]
    exact mul_le_mul htwo (exp_le_exp.mpr he) (exp_pos _).le (exp_pos _).le
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (exp_pos _).le) ha _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith

theorem terminal_scale {n s : ℕ} (hn : 1 ≤ n) (h : n^2 ≤ s) :
    (2 * factor n) ^ cutoff n ≤ exp (4 * (s:ℝ) ^ (0.75:ℝ)) := by
  have hh : (n:ℝ)^2 ≤ s := by exact_mod_cast h
  refine (terminal_factor hn).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine le_trans ?_ (rpow_le_rpow (by positivity) hh (by norm_num))
  rw [← rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num

/-- A strict gap in the incidence exponents pays for the potential and
leaves the same summable envelope at each scale. -/
theorem envelope {p d c : ℝ} (hd : d < p) (hp : (0.82:ℝ) < p)
    (hc : 0 ≤ c) (D : ℝ) :
    ∀ᶠ z : ℝ in atTop, c * exp (D * z ^ d) * exp (-(z ^ p)) ≤
      exp (-(z ^ (0.8:ℝ))) * step z := by
  have h1 := dominate hd D (show (0:ℝ)<1/3 by norm_num)
  have h2 := dominate hp 1 (show (0:ℝ)<1/3 by norm_num)
  have h3 := dominate (show (0.8:ℝ)<p by linarith) 1 (show (0:ℝ)<1/3 by norm_num)
  have ht := damp (show (0:ℝ)<0.82 by norm_num) hc zero_lt_one
  filter_upwards [h1,h2,h3,ht,eventually_ge_atTop (1:ℝ)] with z hz hq hr ht ho
  rw [one_mul] at ht
  have hb : c * exp (-(z ^ (0.82:ℝ))) ≤ step z :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc ho) (exp_pos _).le).trans ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
  rw [mul_assoc, mul_left_comm (exp _), ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc

structure Ready (s : ℕ) : Prop where
  pos : 1 ≤ s
  next : 8 * exp ((s:ℝ) ^ (0.875:ℝ)) * rate s ≤ rebate s * step s
  far : exp (4 * (s:ℝ) ^ (0.75:ℝ)) * rate s ≤ rebate s * step s
  lists : exp (4 * (s:ℝ) ^ (1.5:ℝ)) * fast s ≤ rebate s * step s
  gap : 3 + (s:ℝ) ^ (1.2:ℝ) ≤ (s:ℝ) ^ (1.25:ℝ)

set_option maxHeartbeats 500000 in
theorem ready : ∀ᶠ s : ℕ in atTop, Ready s := by
  have hu := envelope (show (0.875:ℝ)<0.9 by norm_num)
    (by norm_num) (by norm_num : (0:ℝ)≤8) 1
  have hv := envelope (show (0.75:ℝ)<0.9 by norm_num) (by norm_num) zero_le_one 4
  have hw := envelope (show (1.5:ℝ)<2.8 by norm_num) (by norm_num) zero_le_one 4
  have h1 := dominate (show (1.2:ℝ)<1.25 by norm_num) 1 (show (0:ℝ)<1/2 by norm_num)
  have h2 := dominate_const (show (0:ℝ)<1.25 by norm_num) 3 (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually hu,
    tendsto_natCast_atTop_atTop.eventually hv,tendsto_natCast_atTop_atTop.eventually hw,
    tendsto_natCast_atTop_atTop.eventually h1,tendsto_natCast_atTop_atTop.eventually h2]
    with s hs hu hv hw h1 h2
  rw [one_mul] at hu hv hw
  exact ⟨hs,hu,hv,hw,by linarith only [h1,h2]⟩

theorem Ready.strong {s : ℕ} (H : Ready s) {τ : ℝ} (ht : 0 ≤ τ)
    (hb : 1 ≤ 2 * exp (-(2 * τ * ((s^2 : ℕ) : ℝ)))) :
    factor s * exp (2 * τ * ((cutoff s + s^2 : ℕ) : ℝ)) ≤ late s * factor s ^ cutoff s := by
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast H.pos
  have h0 : 0 < (s:ℝ) := zero_lt_one.trans_le h1
  have he : (s:ℝ) ^ (-0.25:ℝ) ≤ 1 :=
    (rpow_le_rpow_of_exponent_le h1 (by norm_num : (-0.25:ℝ) ≤ 0)).trans_eq (rpow_zero _)
  have ht' : 2 * τ * ((s^2 : ℕ):ℝ) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,one_le_div (exp_pos _)] at hb
    exact (exp_le_exp.mp (hb.trans (exp_log (by norm_num : (0:ℝ)<2)).symm.le)).trans
      log_two_le_one
  have hk : 2 * τ * (cutoff s : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cutoff_le H.pos))
      (mul_nonneg (by norm_num) ht)).trans ht'
  have hx : (s:ℝ) ^ (1.25:ℝ) ≤ (cutoff s:ℝ) * ((s:ℝ) ^ (-0.25:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
      (rpow_nonneg h0.le _))
    rw [← rpow_add h0]
    norm_num
  rw [factor,late,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_add,mul_add]
  linarith only [ht',hk,he,hx,H.gap]

#print axioms local_factor
#print axioms terminal_scale
#print axioms ready
#print axioms Ready.strong

end Powers
end StageChain
