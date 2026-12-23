import CubicLabelRoots
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Prime multiplicities in the product of the supply polynomial

Counting positive prime powers and applying the root bound gives
`V_p ≤ 2 (v_p(N!) + M)` as soon as `N² ≤ 2^M`. For `N = R U`
and `2 M ≤ U`, the contribution for a prime at most R is at most
`10 U` times its multiplicity in `R!`. Each larger prime occurs at
most `5 U` times. All these comparisons are over the natural numbers.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel.Supply

open Finset

def valuationSum (N p : ℕ) : ℕ := ∑ n ∈ range N, (poly n).factorization p

variable {p R N M U : ℕ}

lemma power_layers (hp : p.Prime) (h : N ^ 2 < p ^ (M + 1)) :
    valuationSum N p = ∑ e ∈ Ico 1 (M + 1), (roots N p e).card := by
  calc
    _ = ∑ n ∈ range N, ∑ e ∈ Ico 1 (M + 1), if p ^ e ∣ poly n then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (poly_pos n)
        ((poly_le (mem_range.mp hn)).trans_lt h)]
      simp only [sum_boole, Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      simp only [roots, sum_boole, Nat.cast_id]

theorem valuation_bound (hp : p.Prime) (hN : 0 < N) (hM : N ^ 2 ≤ 2 ^ M) :
    valuationSum N p ≤ 2 * (N.factorial.factorization p + M) := by
  have h : N ^ 2 < p ^ (M + 1) :=
    (hM.trans (Nat.pow_le_pow_left hp.two_le M)).trans_lt
      (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self M))
  have hg : N < p ^ (M + 1) :=
    (show N ≤ N ^ 2 by rw [sq]; exact Nat.le_mul_of_pos_left _ hN).trans_lt h
  rw [power_layers hp h]
  calc
    _ ≤ ∑ e ∈ Ico 1 (M + 1), 2 * (N / p ^ e + 1) :=
      sum_le_sum fun e he => root_count hp (mem_Ico.mp he).1 N
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← Nat.factorization_factorial hp
        (Nat.log_lt_of_lt_pow hN.ne' hg)]
      simp

lemma factorial_weight (hp : p.Prime) (N : ℕ) :
    p * N.factorial.factorization p ≤ 2 * N := by
  have h : (p - 1) * N.factorial.factorization p ≤ N := by
    rw [Nat.sub_one_mul_factorization_factorial hp]
    exact Nat.sub_le _ _
  have : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
  exact (Nat.mul_le_mul_right _ this).trans (by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h)

lemma factorial_contains (hp : p.Prime) (R : ℕ) :
    R / p ≤ R.factorial.factorization p := by
  let B := Nat.log p R + 2
  have hb : Nat.log p R < B := by unfold B; omega
  rw [Nat.factorization_factorial hp hb]
  have he : 1 ∈ Ico 1 B := mem_Ico.mpr ⟨le_rfl, by unfold B; omega⟩
  have ht := single_le_sum (f := fun e => R / p ^ e) (fun _ _ => Nat.zero_le _) he
  simpa only [pow_one] using ht

lemma small_factorial (hp : p.Prime) (h : p ≤ R) (U : ℕ) :
    (R * U).factorial.factorization p ≤ 4 * U * R.factorial.factorization p := by
  have ht : 1 ≤ R.factorial.factorization p :=
    (Nat.div_pos h hp.pos).trans_le (factorial_contains hp R)
  have hR : R ≤ 2 * (p * R.factorial.factorization p) := by
    have hmod := Nat.mod_add_div R p
    have hs := (Nat.mod_lt R hp.pos).le.trans
      (Nat.le_mul_of_pos_right p (show 0 < R.factorial.factorization p from ht))
    have hg := Nat.mul_le_mul_left p (factorial_contains hp R)
    omega
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  calc
    _ ≤ 2 * (R * U) := factorial_weight hp _
    _ ≤ 2 * (2 * (p * R.factorial.factorization p) * U) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hR)
    _ = _ := by ring

theorem small_valuation (hp : p.Prime) (h : p ≤ R) (hN : 0 < R * U)
    (hM : (R * U) ^ 2 ≤ 2 ^ M) (hU : 2 * M ≤ U) :
    valuationSum (R * U) p ≤ 10 * U * R.factorial.factorization p := by
  have hm : M ≤ U * R.factorial.factorization p :=
    (show M ≤ U by omega).trans (Nat.le_mul_of_pos_right _
      ((Nat.div_pos h hp.pos).trans_le (factorial_contains hp R)))
  apply (valuation_bound hp hN hM).trans
  calc
    _ ≤ 2 * (4 * U * R.factorial.factorization p + U * R.factorial.factorization p) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (small_factorial hp h U) hm)
    _ = _ := by ring

theorem large_valuation (hp : p.Prime) (h : R < p) (hN : 0 < R * U)
    (hM : (R * U) ^ 2 ≤ 2 ^ M) (hU : 2 * M ≤ U) :
    valuationSum (R * U) p ≤ 5 * U := by
  have hf : (R * U).factorial.factorization p ≤ 2 * U := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    calc
      _ ≤ 2 * (R * U) := factorial_weight hp _
      _ ≤ 2 * (p * U) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.le)
      _ = _ := by ring
  exact (valuation_bound hp hN hM).trans (by omega)

#print axioms valuation_bound
#print axioms small_valuation
#print axioms large_valuation

end Erdos1183.CubicLabel.Supply
