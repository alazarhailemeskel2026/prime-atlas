import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Product bounds for a fourth-power band

The scales numbered a+1 through b form a band of fourth powers. If a and
b are the integer fourth roots at ρm/4 and ρm/2, the lower sum estimate
below gives a total of at least cρm/5 bits once b ≥ 64. This weaker
constant leaves room both for ranking the matrices and for charging
all possible pairs of positions.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MatrixProb

variable {a b m k s t g n : ℕ} {c ρ r W : ℝ}

theorem quart_sum (hab : a ≤ b) :
    (b:ℝ)^4 - (a:ℝ)^4 ≤ ∑ j ∈ Ioc a b, 4*(j:ℝ)^3 := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hset : Ioc a (b+1) = insert (b+1) (Ioc a b) := by
      ext j
      simp only [mem_insert,mem_Ioc]
      omega
    rw [hset,sum_insert (by simp),Nat.cast_succ]
    have h0 : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
    linarith only [ih,h0,sq_nonneg (b:ℝ)]

theorem quart_margin (hb : 64 ≤ b)
    (ha : 4*(a:ℝ)^4 ≤ r) (hu : r ≤ 2*((b:ℝ)+1)^4) :
    r/5 ≤ (b:ℝ)^4 - (a:ℝ)^4 := by
  have h0 : 64*((b:ℝ)+1) ≤ 65*b := by exact_mod_cast (show 64*(b+1) ≤ 65*b by omega)
  have h1 := pow_le_pow_left₀ (by positivity) h0 4
  rw [mul_pow,mul_pow] at h1
  linarith only [h1,ha,hu,pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) 4]

theorem band_weight (Q : ℕ → ℝ) (hs : 0 < s) (hc : 0 ≤ c)
    (hab : a ≤ b) (hb : 64 ≤ b)
    (ha : 4*(a:ℝ)^4 ≤ ρ*m) (hu : ρ*m ≤ 2*((b:ℝ)+1)^4)
    (hq : ∀ j ∈ Ioc a b, (2:ℝ)^(4*c*(j:ℝ)^3/s) ≤ Q j) :
    (2:ℝ)^(c*ρ*m/5) ≤ (∏ j ∈ Ioc a b, Q j)^s := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have h1 := (quart_margin hb ha hu).trans (quart_sum hab)
  calc
    _ ≤ (2:ℝ)^(c * ∑ j ∈ Ioc a b, 4*(j:ℝ)^3) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact (show c*ρ*m/5 = c*(ρ*m/5) by ring).le.trans (mul_le_mul_of_nonneg_left h1 hc)
    _ = ∏ j ∈ Ioc a b, (2:ℝ)^(c*(4*(j:ℝ)^3)) := by
      rw [mul_sum,Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ ∏ j ∈ Ioc a b, (Q j)^s := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro j hj
      have h' := pow_le_pow_left₀ (by positivity) (hq j hj) s
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),div_mul_cancel₀ _ hs'.ne'] at h'
      rw [show c*(4*(j:ℝ)^3)=4*c*(j:ℝ)^3 by ring]
      exact h'
    _ = _ := prod_pow _ _ _

theorem weight_large (hr : 512 ≤ s*r) (hw : (2:ℝ)^(r*m/5) ≤ W^s) :
    (2:ℝ)^(96*m) ≤ W^(s^2) := by
  have hsr := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) m)
  rw [sq s,pow_mul W s s]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hw s)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [hsr,Nat.cast_nonneg (α:=ℝ) m]

/-- A linear budget in t is bounded by m when t is its fourth root
and t³ has absorbed the fixed coefficient. -/
theorem band_small {A : ℕ} (ha : A ≤ t^3) (ht : t^4 ≤ m) (hn : n ≤ t) :
    A*n ≤ m := by
  exact (Nat.mul_le_mul ha hn).trans ((pow_succ t 3).ge.trans ht)

theorem charge_small (ht : 1 ≤ t) (htm : t^4 ≤ m) (hn : n ≤ t)
    (hh : (5+g)*16*s ≤ t^3) : (4*t+1+g*n)*16*s ≤ m := by
  have h := Nat.mul_le_mul_left g hn
  have h' : 4*t+1+g*n ≤ (5+g)*t := by rw [add_mul]; omega
  calc
    _ ≤ (5+g)*t*16*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h')
    _ = (5+g)*16*s*t := by ring
    _ ≤ _ := band_small hh htm le_rfl

/-- A power budget stated directly on the positive real charge A.
The assumptions use one integer g bounding log₂ A. -/
theorem price_bound {A : ℝ} (hs : 0 < s) (hr : 512 ≤ s*r)
    (hw : (2:ℝ)^(r*m/5) ≤ W^s) (ha : 0 ≤ A) (hg : A ≤ (2:ℝ)^g)
    (hk : k ≤ m^2) (hm : m ≤ 2^t) (hh : (4*t+1+g*n)*16*s ≤ m) :
    ((k:ℝ)^2 * (2:ℝ)^(r*m/3200) * 2 * A^n)^400 ≤ W^s := by
  have hk' : (k:ℝ)^2 ≤ (2:ℝ)^(4*t) := by
    have h1 := Nat.pow_le_pow_left (hk.trans (Nat.pow_le_pow_left hm 2)) 2
    rw [← pow_mul,← pow_mul,show t*(2*2) = 4*t by omega] at h1
    exact_mod_cast h1
  have ha' : A^n ≤ (2:ℝ)^(g*n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ ha hg n
  have h1 : (k:ℝ)^2 * 2 * A^n ≤ (2:ℝ)^(4*t+1+g*n) := by
    rw [pow_add,pow_succ (2:ℝ) (4*t)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk' (by norm_num)) ha' (by positivity)
      (by positivity)
  have h2 : (k:ℝ)^2 * (2:ℝ)^(r*m/3200) * 2 * A^n ≤
      (2:ℝ)^(4*t+1+g*n) * (2:ℝ)^(r*m/3200) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
    exact le_of_eq (by ring)
  apply le_trans (pow_le_pow_left₀ (by positivity) h2 400)
  apply le_trans _ hw
  rw [← Real.rpow_natCast (2:ℝ) (4*t+1+g*n),← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h3 : ((4*t+1+g*n:ℕ):ℝ)*16*s ≤ m := by exact_mod_cast hh
  have h4 := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) m)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s by exact_mod_cast hs)
  norm_num only [Nat.cast_ofNat]
  linarith only [h3,h4,Nat.cast_nonneg (α:=ℝ) m]

#print axioms band_weight
#print axioms weight_large
#print axioms price_bound
end MatrixProb
