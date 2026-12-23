import CubicLabelValuations
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# An elementary, quantitative supply of primes 1 modulo 3

For `R = 2^r`, r at least two, take the polynomial product over the N
integers from 0 to N-1, where `N = R^16`. The upper half of this interval
alone contributes at least `15 N r` bits. The primes at most R contribute
at most `10 N r`. The remaining prime factors are 1 modulo 3, and each
contributes at most `160 (N/R) r` bits. Thus the interval from R
(excluded) to `R^32` (included) contains at least R/32 distinct suitable
primes. No prime number theorem or distribution estimate is used.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel.Supply

open Finset Real
noncomputable section

def factors (N : ℕ) : Finset ℕ := (range N).biUnion fun n => (poly n).primeFactors

def largeFactors (R N : ℕ) : Finset ℕ := (factors N).filter fun p => R < p

def totalBits (N : ℕ) : ℝ := ∑ n ∈ range N, logb 2 (poly n)

variable {N M R U p r n : ℕ}

lemma mem_factors (hp : p ∈ factors N) :
    p.Prime ∧ p ≤ N ^ 2 ∧ ∃ n < N, p ∣ poly n := by
  obtain ⟨n, hn, h⟩ := mem_biUnion.mp hp
  have h' := mem_range.mp hn
  exact ⟨Nat.prime_of_mem_primeFactors h, (Nat.le_of_mem_primeFactors h).trans (poly_le h'),
    n, h', Nat.dvd_of_mem_primeFactors h⟩

lemma log_power (r : ℕ) : logb 2 ((2 ^ r : ℕ) : ℝ) = r := by
  rw [Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

lemma log_nonneg_nat (n : ℕ) : 0 ≤ logb 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n from h))

lemma log_from_factors (S : Finset ℕ) (h : n.primeFactors ⊆ S) :
    logb 2 n = ∑ p ∈ S, (n.factorization p : ℝ) * logb 2 p := by
  rw [logb_nat_eq_sum_factorization]
  unfold Finsupp.sum
  apply sum_subset h
  intro p _ hn
  have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hn
  simp only [he, Nat.cast_zero, zero_mul]

lemma total_by_factors (N : ℕ) :
    totalBits N = ∑ p ∈ factors N, (valuationSum N p : ℝ) * logb 2 p := by
  calc
    _ = ∑ n ∈ range N, ∑ p ∈ factors N, ((poly n).factorization p : ℝ) * logb 2 p :=
      sum_congr rfl fun n hn => log_from_factors _ (fun _ hp => mem_biUnion.mpr ⟨n, hn, hp⟩)
    _ = _ := by
      rw [sum_comm]
      simp only [valuationSum, Nat.cast_sum, sum_mul]

lemma factorial_subset (S : Finset ℕ) (R : ℕ) :
    (∑ p ∈ S, (R.factorial.factorization p : ℝ) * logb 2 p) ≤ (R : ℝ) * logb 2 R := by
  calc
    _ ≤ ∑ p ∈ S ∪ R.factorial.primeFactors, (R.factorial.factorization p : ℝ) * logb 2 p :=
      sum_le_sum_of_subset_of_nonneg subset_union_left
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_nonneg_nat p))
    _ = logb 2 R.factorial := (log_from_factors _ subset_union_right).symm
    _ ≤ logb 2 ((R : ℝ) ^ R) := logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast Nat.factorial_pos R) (by exact_mod_cast Nat.factorial_le_pow R)
    _ = _ := logb_pow _ _ _

lemma total_lower (hN : N = 2 * M) (hM : 2 ^ (15 * r) ≤ M) :
    (N : ℝ) * 15 * r ≤ totalBits N := by
  have hs : Ico M N ⊆ range N := fun _ hn => mem_range.mpr (mem_Ico.mp hn).2
  have hcard : (Ico M N).card = M := by rw [Nat.card_Ico]; omega
  have hl (n) (hn : n ∈ Ico M N) : 2 ^ (30 * r) ≤ poly n := by
    calc
      _ = (2 ^ (15 * r)) ^ 2 := by rw [← pow_mul, show 15 * r * 2 = 30 * r by ring]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left (hM.trans (mem_Ico.mp hn).1) 2
      _ ≤ poly n := by unfold poly; omega
  calc
    _ = ∑ _n ∈ Ico M N, logb 2 ((2 ^ (30 * r) : ℕ) : ℝ) := by
      rw [sum_const, nsmul_eq_mul, hcard, log_power, hN]
      push_cast
      ring
    _ ≤ ∑ n ∈ Ico M N, logb 2 (poly n) :=
      sum_le_sum fun n hn => logb_le_logb_of_le (by norm_num) (by positivity)
        (by exact_mod_cast hl n hn)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => log_nonneg_nat _)

lemma total_upper (hN : 0 < R * U) (hM : (R * U) ^ 2 ≤ 2 ^ M) (hU : 2 * M ≤ U) :
    totalBits (R * U) ≤
      (largeFactors R (R * U)).card * ((5 : ℝ) * U * M) +
      (10 : ℝ) * U * ((R : ℝ) * logb 2 R) := by
  rw [total_by_factors, ← sum_filter_add_sum_filter_not _ (fun p => R < p)]
  apply add_le_add
  · calc
      _ ≤ ∑ _p ∈ largeFactors R (R * U), (5 : ℝ) * U * M := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp', hgt⟩ := mem_filter.mp hp
        obtain ⟨hprime,hbound,_⟩ := mem_factors hp'
        have hv := large_valuation hprime hgt hN hM hU
        have hl : logb 2 p ≤ M := by
          rw [← log_power M]
          exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast hprime.pos)
            (by exact_mod_cast hbound.trans hM)
        exact mul_le_mul (by exact_mod_cast hv) hl (log_nonneg_nat p) (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  · let S := (factors (R * U)).filter (fun p => ¬R < p)
    calc
      _ ≤ ∑ p ∈ S, (10 : ℝ) * U * ((R.factorial.factorization p : ℝ) * logb 2 p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp', hle⟩ := mem_filter.mp hp
        have hv := small_valuation (mem_factors hp').1 (le_of_not_gt hle) hN hM hU
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (log_nonneg_nat p)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (factorial_subset S R) (by positivity)

lemma supply_inequality (h : 2 ≤ r) :
    2 * (32 * r) ≤ 2 ^ (15 * r) := by
  calc
    _ = 2 ^ 6 * r := by ring
    _ ≤ 2 ^ 6 * 2 ^ r := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (6 + r) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma count_large (hr : 2 ≤ r) (hR : R = 2 ^ r) (hU : U = 2 ^ (15 * r)) :
    R ≤ 32 * (largeFactors R (R * U)).card := by
  have hR' : 0 < R := by rw [hR]; positivity
  have hU' : 0 < U := by rw [hU]; positivity
  have hN : R * U = 2 ^ (16 * r) := by
    rw [hR,hU, ← pow_add, show r + 15 * r = 16 * r by ring]
  have hM : (R * U) ^ 2 ≤ 2 ^ (32 * r) := by
    rw [hN, ← pow_mul, show 16 * r * 2 = 32 * r by ring]
  have hU'' : 2 * (32 * r) ≤ U := hU.symm ▸ supply_inequality hr
  have hh : R * U = 2 * 2 ^ (16 * r - 1) := by
    rw [hN, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ 16 * r by omega)]
  have hb : 2 ^ (15 * r) ≤ 2 ^ (16 * r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht := (total_lower hh hb).trans (total_upper (Nat.mul_pos hR' hU') hM hU'')
  rw [show logb 2 R = r by rw [hR, log_power]] at ht
  push_cast at ht
  have hx : (0 : ℝ) < 5 * U * r := by
    have hr' : 0 < r := by omega
    positivity
  have hy : (R : ℝ) ≤ 32 * (largeFactors R (R * U)).card := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [ht]
  exact_mod_cast hy

/-- There are at least 2^r/32 suitable primes between the two explicit endpoints. -/
theorem prime_supply (r : ℕ) (hr : 2 ≤ r) :
    ∃ S : Finset ℕ, 2 ^ r ≤ 32 * S.card ∧
      ∀ p ∈ S, p.Prime ∧ p % 3 = 1 ∧ 2 ^ r < p ∧ p ≤ 2 ^ (32 * r) := by
  let R := 2 ^ r
  let U := 2 ^ (15 * r)
  refine ⟨largeFactors R (R * U), count_large hr rfl rfl, ?_⟩
  intro p hp
  obtain ⟨hp', hgt⟩ := mem_filter.mp hp
  obtain ⟨hprime,hbound,n,_,hn⟩ := mem_factors hp'
  have hR : 4 ≤ R := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr
  have hp3 : p ≠ 3 := by omega
  refine ⟨hprime, prime_residue hprime hp3 hn, hgt, hbound.trans ?_⟩
  unfold R U
  rw [← pow_add, ← pow_mul, show (r + 15 * r) * 2 = 32 * r by ring]

#print axioms total_lower
#print axioms total_upper
#print axioms prime_supply

end
end Erdos1183.CubicLabel.Supply
