import SparsePenaltyTrials
import Mathlib.Tactic.GCongr

/-!
# A numerical uniform upper tail for smaller trials

For r between X^60 and X^400 and at most ⌊X⌋ shifts, the failure
probability for one trial is at most exp(−X^13). Two such tails for
each query still give a total at most X^(−5000) = n^(−5).
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset PilotTransfer Real
open scoped Classical

variable {X C : ℝ} {r : ℕ} {A S E : Finset ℤ} {p : Profile}

def variance (C X y : ℝ) : ℝ := 16 * C^2 * X^3 * y^1406

theorem trial_variance (h : Near X A.card) (hs : S.card ≤ ⌊X⌋₊)
    (hc : 1 ≤ C) (b : Bool) :
    (trial A S C b).varianceBudget ≤ variance C X (scale A.card) := by
  have hx := h.pos
  have hy := scale_nonneg A.card
  have ht := (Nat.cast_le.mpr hs).trans (Nat.floor_le hx.le)
  have hp : 1 ≤ (trial A S C b).price := one_le_pow₀ h.child
  refine ((trial A S C b).variance_bound hc
    (trial_mult_le A S (zero_le_one.trans hc) b) hp).trans ?_
  change 16 * C^2 * (A.card : ℝ) * (S.card : ℝ)^3 * scale A.card ^ 6 *
    (scale A.card ^ 200)^2 ≤ _
  calc
    _ ≤ 16 * C^2 * (A.card : ℝ) * X^3 * scale A.card ^ 6 * (scale A.card ^ 200)^2 := by
      gcongr
    _ = _ := by rw [← scale_pow A.card]; unfold variance; ring

theorem tail_power (h : Near X r) : 32 * X^16 ≤ scale r ^ 394 := by
  have hx := h.pos
  have h₂ : (32 : ℝ) ≤ X^2 :=
    le_trans (by norm_num : (32 : ℝ) ≤ 16^2) (pow_le_pow_left₀ (by norm_num) h.large _)
  calc
    _ ≤ X^2 * X^16 := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hx.le _)
    _ = (X^6)^3 := by ring
    _ ≤ (scale r ^ 100)^3 := pow_le_pow_left₀ (pow_nonneg hx.le _) h.lower_power _
    _ = scale r ^ 300 := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ h.child (by decide)

theorem tail_exp (h : Near X r) (hc : 0 < C) :
    exp (-(target C r ^ 2) / (2 * variance C X (scale r))) ≤ exp (-(X^13)) := by
  have hx := h.pos
  have hy := scale_pos h.nonempty
  rw [exp_le_exp, neg_div, neg_le_neg_iff, variance, le_div_iff₀ (by positivity)]
  calc
    _ = 32 * X^16 * (C^2 * scale r ^ 1406) := by ring
    _ ≤ scale r ^ 394 * (C^2 * scale r ^ 1406) :=
      mul_le_mul_of_nonneg_right (tail_power h) (by positivity)
    _ = _ := by unfold target; ring

theorem trial_tail (h : Near X A.card) (hs : S.card ≤ ⌊X⌋₊)
    (hc : 1 ≤ C) (hp : Sparse p) (b : Bool)
    (he : (trial A S C b).inputs ⊆ E)
    (hm : (trial A S C b).mean p ≤ target C A.card) :
    siteProb p E (fun w => 2 * target C A.card < (trial A S C b).signal w) ≤
      exp (-(X^13)) := by
  have hx := h.pos
  have hy := scale_pos h.nonempty
  have hc' := zero_lt_one.trans_le hc
  have hv : 0 < variance C X (scale A.card) := by unfold variance; positivity
  have ht : 0 < target C A.card := by unfold target; positivity
  rw [two_mul]
  exact ((trial A S C b).tail hp.unit he hm (trial_variance h hs hc b) hv ht).trans
    (tail_exp h hc')

theorem query_decay (hx : 16 ≤ X) :
    X^2000 * (X^2002)^⌊X⌋₊ * (2 * exp (-(X^13))) ≤ 1 / X^5000 := by
  have hx₀ : 0 < X := by linarith
  have hx₁ : 1 ≤ X := by linarith
  have hb : X ≤ exp X := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp X)
  have h₂ : 2 ≤ exp X := (show 2 ≤ X by linarith).trans hb
  have h₃ : 9003 * X^2 ≤ X^13 := by
    have h₄ : (9003 : ℝ) ≤ X^4 :=
      le_trans (by norm_num : (9003 : ℝ) ≤ 16^4) (pow_le_pow_left₀ (by norm_num) hx _)
    calc
      _ ≤ X^4 * X^2 := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = X^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)
  rw [le_div_iff₀ (pow_pos hx₀ _)]
  calc
    _ ≤ (exp X)^2000 * ((exp X)^2002)^⌊X⌋₊ * (exp X * exp (-(X^13))) * (exp X)^5000 := by
      gcongr
    _ ≤ 1 := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul,
        ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_one_iff]
      have h₅ := mul_le_mul_of_nonneg_right (Nat.floor_le hx₀.le) hx₀.le
      have h₆ := le_self_pow₀ hx₁ (by decide : (2 : ℕ) ≠ 0)
      norm_num
      linarith only [h₃, h₅, h₆]

#print axioms trial_variance
#print axioms trial_tail
#print axioms query_decay
end SparsePenalty
