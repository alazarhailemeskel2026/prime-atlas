import CubicLabelWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A uniform geometric bound on the sum over divisors

Use precisely the ceiling in Section 12. A direct generating polynomial
bound replaces the asymptotic count of small complementary divisors.
If all primes are at least `2^80`, a cofactor below P has at most one
fortieth as many prime factors as Q. Weighting each cofactor prime by
`1/32` now gives a summable estimate on the entire divisor lattice.
In particular the binary saving is at least `width Q / 16` once the
modulus has 32 prime factors. No prime supply estimate is assumed
beyond these explicit finite conditions on the single stage.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

open Finset
noncomputable section

def bins (t : ℕ) : ℕ := ⌈(2 : ℝ) ^ (23 * (t : ℝ) / 20)⌉₊

lemma bins_pos (t : ℕ) : 0 < bins t :=
  Nat.one_le_ceil_iff.mpr (by positivity)

lemma base_bounds : (11 : ℝ) / 5 ≤ (2 : ℝ) ^ ((23 : ℝ) / 20) ∧
    (2 : ℝ) ^ ((23 : ℝ) / 20) ≤ (9 : ℝ) / 4 := by
  have h : ((2 : ℝ) ^ ((23 : ℝ) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ (23 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 20) (by decide) (by positivity)
    rw [h]
    norm_num
  · apply le_of_pow_le_pow_left₀ (n := 20) (by decide) (by norm_num)
    rw [h]
    norm_num

lemma unrounded (t : ℕ) : (11 / 5 : ℝ) ^ t ≤ (2 : ℝ) ^ (23 * (t : ℝ) / 20) ∧
    (2 : ℝ) ^ (23 * (t : ℝ) / 20) ≤ (9 / 4 : ℝ) ^ t := by
  rw [show (23 * (t : ℝ) / 20) = (23 / 20) * t by ring,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨pow_le_pow_left₀ (by norm_num) base_bounds.1 _,
    pow_le_pow_left₀ (by positivity) base_bounds.2 _⟩

theorem bins_bounds (t : ℕ) : (11 / 5 : ℝ) ^ t ≤ bins t ∧
    (bins t : ℝ) ≤ 2 * (9 / 4 : ℝ) ^ t ∧ bins t ≤ 2 ^ (2 * t) := by
  refine ⟨(unrounded t).1.trans (Nat.le_ceil _), ?_, ?_⟩
  · unfold bins
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    rw [two_mul]
    exact add_le_add (unrounded t).2 (one_le_pow₀ (by norm_num))
  · unfold bins
    rw [Nat.ceil_le, pow_mul, Nat.cast_pow]
    exact (unrounded t).2.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

variable {Q a : ℕ}

lemma few_cofactor_primes (hq : Squarefree Q)
    (hbig : ∀ p ∈ Q.primeFactors, 2 ^ 80 ≤ p) (ha : a ∈ Q.divisors)
    (h : Q / a < bins (width Q)) :
    40 * width (Q / a) ≤ width Q := by
  have hg : Q / a ∈ Q.divisors := Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), hq.ne_zero⟩
  have he : 2 ^ (80 * width (Q / a)) ≤ (2 : ℕ) ^ (2 * width Q) := by
    rw [pow_mul]
    exact (prime_product_lower hq hbig hg).trans (h.le.trans (bins_bounds _).2.2)
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  omega

lemma small_weight {h t : ℕ} (hh : 40 * h ≤ t) :
    (32 : ℝ) ^ h ≤ (11 / 10 : ℝ) ^ t := by
  calc
    _ ≤ ((11 / 10 : ℝ) ^ (40 : ℕ)) ^ h :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (11 / 10 : ℝ) ^ (40 * h) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hh

lemma cofactor_majorant {p : ℝ} (hp : 0 ≤ p) {h r t : ℕ} (hh : 40 * h ≤ t) :
    p / 3 ^ r ≤ p * (11 / 10 : ℝ) ^ t * ((1 / 3 : ℝ) ^ r * (1 / 32 : ℝ) ^ h) := by
  have e : (32 : ℝ) ^ h * (1 / 32 : ℝ) ^ h = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = p * (1 / 3 : ℝ) ^ r * (32 ^ h * (1 / 32 : ℝ) ^ h) := by
      rw [e, mul_one, div_pow, one_pow, mul_one_div]
    _ = p * 32 ^ h * ((1 / 3 : ℝ) ^ r * (1 / 32 : ℝ) ^ h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (small_weight hh) hp) (by positivity)

lemma ratio_majorant (hq : Squarefree Q) (hbig : ∀ p ∈ Q.primeFactors, 2 ^ 80 ≤ p)
    (ha : a ∈ Q.divisors) :
    ratio Q (bins (width Q)) a ≤ 1 / (bins (width Q) : ℝ) +
      bins (width Q) * (11 / 10 : ℝ) ^ width Q *
        ((1 / 3 : ℝ) ^ width a * (1 / 32 : ℝ) ^ width (Q / a)) := by
  rw [ratio_formula ha]
  have hg : (0 : ℝ) < (Q / a : ℕ) := by exact_mod_cast cofactor_pos ha
  have hp : (0 : ℝ) < bins (width Q) := by exact_mod_cast bins_pos _
  rcases lt_or_ge (Q / a) (bins (width Q)) with h | h
  · rw [min_eq_right (by exact_mod_cast h.le : ((Q / a : ℕ) : ℝ) ≤ bins (width Q))]
    apply le_add_of_nonneg_of_le (by positivity)
    have ht := few_cofactor_primes hq hbig ha h
    apply le_trans _ (cofactor_majorant (r := width a) hp.le ht)
    apply (div_le_iff₀ hg).mpr
    rw [mul_comm _ ((Q / a : ℕ) : ℝ), ← mul_div_assoc]
    exact min_le_right _ _
  · rw [min_eq_left (by exact_mod_cast h : (bins (width Q) : ℝ) ≤ (Q / a : ℕ))]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact div_le_div_of_nonneg_right (min_le_left _ _) hp.le

lemma large_divisor_sum (hq : Squarefree Q) :
    (∑ _a ∈ Q.divisors, 1 / (bins (width Q) : ℝ)) ≤ (10 / 11 : ℝ) ^ width Q := by
  rw [sum_const, nsmul_eq_mul, divisor_count hq, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  calc
    _ ≤ 2 ^ width Q / (11 / 5 : ℝ) ^ width Q :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (bins_bounds _).1
    _ = _ := by rw [← div_pow]; norm_num

lemma small_divisor_sum (hq : Squarefree Q) :
    (∑ a ∈ Q.divisors, bins (width Q) * (11 / 10 : ℝ) ^ width Q *
        ((1 / 3 : ℝ) ^ width a * (1 / 32 : ℝ) ^ width (Q / a))) ≤
      2 * (10 / 11 : ℝ) ^ width Q := by
  rw [← mul_sum, divisor_polynomial hq]
  calc
    _ ≤ 2 * (9 / 4 : ℝ) ^ width Q * (11 / 10 : ℝ) ^ width Q *
        (1 / 3 + 1 / 32 : ℝ) ^ width Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (bins_bounds _).2.1 (by positivity)) (by positivity)
    _ = 2 * (9 / 4 * (11 / 10) * (1 / 3 + 1 / 32) : ℝ) ^ width Q := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by norm_num)

/-- An explicit bound valid even before the width reaches 32. -/
theorem geometric_saving (hq : Squarefree Q) (hbig : ∀ p ∈ Q.primeFactors, 2 ^ 80 ≤ p) :
    normalizer Q (bins (width Q)) ≤ 3 * (10 / 11 : ℝ) ^ width Q := by
  unfold normalizer
  apply (sum_le_sum (fun _ ha => ratio_majorant hq hbig ha)).trans
  rw [sum_add_distrib]
  exact (add_le_add (large_divisor_sum hq) (small_divisor_sum hq)).trans (le_of_eq (by ring))

lemma geometric_to_binary (t : ℕ) (ht : 32 ≤ t) :
    3 * (10 / 11 : ℝ) ^ t ≤ (2 : ℝ) ^ (-(t : ℝ) / 16) := by
  have hs : (3 : ℝ) ≤ ((19 / 20 : ℝ) / (10 / 11)) ^ t :=
    (show (3 : ℝ) ≤ ((19 / 20 : ℝ) / (10 / 11)) ^ (32 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) ht)
  rw [div_pow] at hs
  have he : (19 / 20 : ℝ) ≤ (2 : ℝ) ^ ((-1 : ℝ) / 16) := by
    apply le_of_pow_le_pow_left₀ (n := 16) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show ((-1 : ℝ) / 16) * (↑(16 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  apply ((le_div_iff₀ (by positivity : (0 : ℝ) < (10 / 11 : ℝ) ^ t)).mp hs).trans
  rw [show -(t : ℝ) / 16 = (-1 / 16) * t by ring,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  exact pow_le_pow_left₀ (by norm_num) he _

theorem binary_saving (hq : Squarefree Q) (hbig : ∀ p ∈ Q.primeFactors, 2 ^ 80 ≤ p)
    (ht : 32 ≤ width Q) :
    normalizer Q (bins (width Q)) ≤ (2 : ℝ) ^ (-(width Q : ℝ) / 16) :=
  (geometric_saving hq hbig).trans (geometric_to_binary _ ht)

#print axioms bins_bounds
#print axioms geometric_saving
#print axioms binary_saving

end
end Erdos1183.CubicLabel
