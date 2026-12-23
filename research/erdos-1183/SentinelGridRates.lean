import GeoLabelRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp

/-!
# Uniform scales for the sentinel grid

For a positive lower length coefficient a and a fixed L at least
eight, all numerical conditions hold above a single threshold. We use
the largest dyadic index below m/L, a bin exponent of floor(ell^0.02)
and a tuple length of ceil(m/(8h)). The logarithmic cost of recording
the selected positions is absorbed both by the incidence allowance and
by the lower bound a m for the length of a word.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset Real Filter
open scoped Classical

def index (L : ℝ) (m : ℕ) : ℕ := 2 ^ Nat.log 2 ⌊(m:ℝ) / L⌋₊
def exponent (ell : ℕ) : ℕ := ⌊(ell:ℝ) ^ (1/50:ℝ)⌋₊
def probes (m ell : ℕ) : ℕ := ⌈(m:ℝ) / (8 * exponent ell)⌉₊
def threshold (m : ℕ) : ℕ := ⌈(m:ℝ) ^ (985/1000:ℝ)⌉₊
def meshBits (C ell : ℕ) : ℕ := C * ell - ell - exponent ell

structure Regime (a L : ℝ) (m : ℕ) : Prop where
  large : 4096 ≤ m
  above : L ≤ m
  upper : 2*L < (m:ℝ)^(1/10:ℝ)
  negligible : 400 * (m:ℝ)^(995/1000:ℝ) ≤ (m:ℝ)/10000
  small : 400 * (m:ℝ)^(995/1000:ℝ) ≤ a*m

variable {a L : ℝ} {m ell k C : ℕ}

private theorem absorb {z : ℝ} (hz : 0 < z) :
    ∀ᶠ m : ℕ in atTop, 400 * (m:ℝ)^(995/1000:ℝ) ≤ z*m := by
  have h : Tendsto (fun m : ℕ => (m:ℝ)^(5/1000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (400/z)),eventually_ge_atTop 1] with m hm hp
  have hp' : 0 < (m:ℝ) := Nat.cast_pos.mpr hp
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp hm)
    (show 0 ≤ (m:ℝ)^(995/1000:ℝ) by positivity)
  rw [mul_right_comm,← rpow_add hp',show (5/1000:ℝ)+995/1000 = 1 by norm_num,
    rpow_one,mul_comm (m:ℝ)] at he
  exact he

theorem regime_eventually (ha : 0 < a) (L : ℝ) :
    ∀ᶠ m : ℕ in atTop, Regime a L m := by
  have h₁ : Tendsto (fun m : ℕ => (m:ℝ)^(1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4096,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop L),h₁.eventually (eventually_gt_atTop (2*L)),
    absorb (by norm_num : (0:ℝ)<1/10000),absorb ha] with m hm hL hu hn hs
  exact ⟨hm,hL,hu,by linarith,hs⟩

theorem index_pos (L : ℝ) (m : ℕ) : 0 < index L m := Nat.two_pow_pos _

theorem index_range (hL : 0 < L) (hm : L ≤ m) :
    (index L m : ℝ) ≤ m / L ∧ (m:ℝ) / L < 2 * index L m := by
  let n := ⌊(m:ℝ) / L⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hL).mpr hm)
  have hu : index L m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hl : n < index L m * 2 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ] at h
    exact h
  refine ⟨(Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity)),?_⟩
  have he : (n:ℝ)+1 ≤ 2 * (index L m:ℝ) := by
    rw [mul_comm]
    exact_mod_cast hl
  exact (Nat.lt_floor_add_one _).trans_le he

theorem exp_range (hp : 0 < ell) : 1 ≤ exponent ell ∧ exponent ell ≤ ell := by
  have h : 1 ≤ (ell:ℝ) := by exact_mod_cast hp
  constructor
  · exact Nat.le_floor (by rw [Nat.cast_one]; exact one_le_rpow h (by norm_num))
  · apply Nat.floor_le_of_le
    exact rpow_le_self_of_one_le h (by norm_num)

theorem probes_enough (m : ℕ) (hp : 0 < ell) :
    m ≤ 8 * (exponent ell * probes m ell) := by
  have hh := (exp_range hp).1
  have h : 0 < 8 * (exponent ell:ℝ) := by positivity
  have he := (div_le_iff₀ h).mp
    (show (m:ℝ) / (8*exponent ell) ≤ probes m ell from Nat.le_ceil _)
  rw [mul_comm, mul_assoc] at he
  exact_mod_cast he

namespace Regime
variable (g : Regime a L m)
include g

theorem pos : 0 < m := lt_of_lt_of_le (by decide : 0 < 4096) g.large

theorem cast_one : 1 ≤ (m:ℝ) := by exact_mod_cast g.pos

theorem high (hL : 0 < L) : (m:ℝ)^(9/10:ℝ) < index L m := by
  have hn : 0 < (m:ℝ) := zero_lt_one.trans_le g.cast_one
  have hi : 0 < (index L m:ℝ) := Nat.cast_pos.mpr (index_pos _ _)
  have h := (div_lt_iff₀ hL).mp (index_range hL g.above).2
  apply (mul_lt_mul_iff_left₀ (rpow_pos_of_pos hn (1/10:ℝ))).mp
  rw [← rpow_add hn,show (9/10:ℝ)+1/10 = 1 by norm_num,rpow_one]
  linarith only [h,mul_lt_mul_of_pos_left g.upper hi]

theorem low (hL : 8 ≤ L) : index L m + exponent (index L m) ≤ m - m/16 := by
  have hl : 0 < L := by linarith
  have he := (le_div_iff₀ hl).mp (index_range hl g.above).1
  have hn : index L m * 8 ≤ m := by
    have hu := (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (index L m))).trans he
    exact_mod_cast hu
  have hd := (exp_range (index_pos L m)).2
  omega

theorem mesh (hL : 8 ≤ L) (hC : 4*L ≤ C) :
    index L m + exponent (index L m) + meshBits C (index L m) = C * index L m ∧
    m ≤ index L m + meshBits C (index L m) := by
  have hl : 0 < L := by linarith
  have he := (div_lt_iff₀ hl).mp (index_range hl g.above).2
  have hh : 2*m ≤ C * index L m := by
    have hu : 2*(m:ℝ) ≤ (C:ℝ)*index L m := by
      linarith only [he,mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (index L m))]
    exact_mod_cast hu
  have hd := g.low hL
  unfold meshBits
  omega

theorem probes_le (hL : 0 < L) : probes m (index L m) ≤ threshold m := by
  let i := index L m
  have hm : 0 < (m:ℝ) := zero_lt_one.trans_le g.cast_one
  have he : 1 ≤ (exponent i:ℝ) := by exact_mod_cast (exp_range (index_pos L m)).1
  have h₁ : (m:ℝ)^(15/1000:ℝ) ≤ 8 * exponent i := by
    have h₂ := rpow_le_rpow (by positivity) (g.high hL).le (by norm_num : (0:ℝ) ≤ 1/50)
    rw [← rpow_mul hm.le] at h₂
    have h₃ := (rpow_le_rpow_of_exponent_le g.cast_one
      (by norm_num : (15/1000:ℝ) ≤ 9/10 * (1/50))).trans h₂
    have h₄ : (i:ℝ)^(1/50:ℝ) < (exponent i:ℝ)+1 := Nat.lt_floor_add_one _
    change (m:ℝ)^(15/1000:ℝ) ≤ (i:ℝ)^(1/50:ℝ) at h₃
    linarith
  apply Nat.ceil_mono
  apply (div_le_iff₀ (by positivity : 0 < 8 * (exponent i:ℝ))).mpr
  have h := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (m:ℝ)^(985/1000:ℝ) by positivity)
  rw [← rpow_add hm,show (985/1000:ℝ)+15/1000 = 1 by norm_num,rpow_one] at h
  exact h

end Regime

namespace Regime
variable (g : Regime a L m)
include g

theorem threshold_size : (threshold m:ℝ) ≤ 2 * (m:ℝ)^(985/1000:ℝ) := by
  have hu := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)^(985/1000:ℝ) by positivity)
  have hb := one_le_rpow g.cast_one (by norm_num : (0:ℝ) ≤ 985/1000)
  unfold threshold
  linarith

theorem threshold_cost : (threshold m:ℝ) ≤ 400 * (m:ℝ)^(995/1000:ℝ) := by
  have hp := rpow_le_rpow_of_exponent_le g.cast_one
    (by norm_num : (985/1000:ℝ) ≤ 995/1000)
  have hh := g.threshold_size
  linarith [show 0 ≤ (m:ℝ)^(995/1000:ℝ) by positivity]

theorem threshold_le (hk : a*m ≤ k) : threshold m ≤ k :=
  Nat.cast_le.mp (g.threshold_cost.trans (g.small.trans hk))

theorem few (hL : 0 < L) : 1000 * probes m (index L m) ≤ m := by
  have h : (1000:ℝ) * probes m (index L m) ≤ m := by
    have ht : (probes m (index L m):ℝ) ≤ threshold m := Nat.cast_le.mpr (g.probes_le hL)
    linarith [g.threshold_cost,g.negligible,Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast h

theorem logarithmic (hL : 0 < L) :
    (probes m (index L m):ℝ) * logb 2 m ≤ 400 * (m:ℝ)^(995/1000:ℝ) := by
  have hm := zero_lt_one.trans_le g.cast_one
  have ht : (probes m (index L m):ℝ) ≤ threshold m := Nat.cast_le.mpr (g.probes_le hL)
  refine (mul_le_mul (ht.trans g.threshold_size) (GeoLabel.log_power hm)
    (logb_nonneg (by norm_num) g.cast_one) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← rpow_add hm,show (985/1000:ℝ) + 0.01 = 995/1000 by norm_num]
  norm_num

theorem tuple_cost (hL : 0 < L) :
    (m:ℝ)^probes m (index L m) ≤ (2:ℝ)^((m:ℝ)/10000) := by
  have hm := zero_lt_one.trans_le g.cast_one
  rw [← logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity),logb_pow]
  exact (g.logarithmic hL).trans g.negligible

theorem prescriptions (hL : 0 < L) (hlo : a*m ≤ k) (hhi : k ≤ m) :
    (k * (k*m^2))^probes m (index L m) ≤ 2^(10*k) := by
  let t := probes m (index L m)
  have hm := zero_lt_one.trans_le g.cast_one
  have hh : k * (k*m^2) ≤ m^4 := by
    refine (Nat.mul_le_mul hhi (Nat.mul_le_mul_right _ hhi)).trans_eq ?_
    ring
  have hc : (m:ℝ)^(4*t) ≤ (2:ℝ)^(10*k) := by
    rw [← rpow_natCast (2:ℝ) (10*k),
      ← logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity),logb_pow]
    push_cast
    have h : (t:ℝ) * logb 2 m ≤ k := (g.logarithmic hL).trans (g.small.trans hlo)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine (Nat.pow_le_pow_left hh t).trans ?_
  rw [← pow_mul]
  exact_mod_cast hc

end Regime

#print axioms regime_eventually
#print axioms index_range
#print axioms probes_enough
#print axioms Regime.high
#print axioms Regime.low
#print axioms Regime.mesh
#print axioms Regime.probes_le
#print axioms Regime.threshold_le
#print axioms Regime.few
#print axioms Regime.tuple_cost
#print axioms Regime.prescriptions

end SentinelGrid
