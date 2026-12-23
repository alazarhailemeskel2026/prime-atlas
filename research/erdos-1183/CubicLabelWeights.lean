import CubicLabelDigits
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Divisor weights and normalization

Here the argument of a weight is the complementary divisor `a = Q/g`.
The extension cost is W, the integral frequency cost is M, the normalizer
is s, and the normalized weight is H from Section 12. These estimates
include every divisor, even a = 1 or a = Q. The last identity is the
two-variable generating polynomial for squarefree divisors.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

open Finset
noncomputable section

def width (a : ℕ) : ℕ := a.primeFactors.card

def extensionCost (Q P a : ℕ) : ℝ :=
  (Q : ℝ) * a ^ 2 * min 1 (((Q / a : ℕ) : ℝ) * P / 3 ^ width a)

def ratio (Q P a : ℕ) : ℝ := extensionCost Q P a / massCost Q P a

def normalizer (Q P : ℕ) : ℝ := ∑ a ∈ Q.divisors, ratio Q P a

def normalized (Q P a : ℕ) : ℝ := massCost Q P a * normalizer Q P

variable {Q P a r : ℕ}

lemma cofactor_pos (ha : a ∈ Q.divisors) : 0 < Q / a :=
  Nat.div_pos (Nat.divisor_le ha) (Nat.pos_of_mem_divisors ha)

lemma mass_bounds (hp : 0 < P) (ha : a ∈ Q.divisors) :
    Q ≤ massCost Q P a ∧ massCost Q P a ≤ Q ^ 3 := by
  have ha' := Nat.pos_of_mem_divisors ha
  have hg := cofactor_pos ha
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
  unfold massCost
  constructor
  · exact (Nat.le_mul_of_pos_right _ (pow_pos ha' 2)).trans
      (Nat.le_mul_of_pos_right _ (lt_min hp hg))
  · calc
      _ ≤ Q * a ^ 2 * (Q / a) := Nat.mul_le_mul_left _ (min_le_right _ _)
      _ = Q * a * (a * (Q / a)) := by ring
      _ = Q * a * Q := by rw [he]
      _ ≤ Q * Q * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.divisor_le ha))
      _ = Q ^ 3 := by ring

lemma mass_pos (hp : 0 < P) (ha : a ∈ Q.divisors) : 0 < massCost Q P a :=
  (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)).trans_le (mass_bounds hp ha).1

lemma prime_product_lower (hq : Squarefree Q) (hr : ∀ p ∈ Q.primeFactors, r ≤ p)
    (ha : a ∈ Q.divisors) : r ^ width a ≤ a := by
  have hd := Nat.dvd_of_mem_divisors ha
  calc
    _ = ∏ _p ∈ a.primeFactors, r := (prod_const _).symm
    _ ≤ ∏ p ∈ a.primeFactors, p :=
      prod_le_prod' fun p h => hr p (Nat.primeFactors_mono hd hq.ne_zero h)
    _ = a := Nat.prod_primeFactors_of_squarefree (hq.squarefree_of_dvd hd)

lemma extension_pos (hp : 0 < P) (ha : a ∈ Q.divisors) : 0 < extensionCost Q P a := by
  have hQ := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)
  have ha' := Nat.pos_of_mem_divisors ha
  have hg := cofactor_pos ha
  unfold extensionCost
  positivity

lemma extension_bounds (hq : Squarefree Q) (h3 : ∀ p ∈ Q.primeFactors, 3 ≤ p)
    (hp : 0 < P) (ha : a ∈ Q.divisors) :
    1 ≤ extensionCost Q P a ∧ extensionCost Q P a ≤ massCost Q P a := by
  have hQ := Nat.pos_of_ne_zero hq.ne_zero
  have ha' := Nat.pos_of_mem_divisors ha
  have hg := cofactor_pos ha
  have hx : a ≤ Q * a ^ 2 := by
    rw [sq]
    exact (Nat.le_mul_of_pos_right a ha').trans (Nat.le_mul_of_pos_left _ hQ)
  have hy : 3 ^ width a ≤ Q * a ^ 2 * ((Q / a) * P) :=
    (prime_product_lower hq h3 ha).trans (hx.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hg hp)))
  unfold extensionCost massCost
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  constructor
  · apply le_min
    · exact_mod_cast (show 1 ≤ Q * a ^ 2 from ha'.trans_le hx)
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hy
  · apply (min_le_left _ _).trans
    exact_mod_cast Nat.le_mul_of_pos_right (Q * a ^ 2) (lt_min hp hg)

lemma ratio_formula (ha : a ∈ Q.divisors) (P : ℕ) : ratio Q P a =
    min 1 (((Q / a : ℕ) : ℝ) * P / 3 ^ width a) / min (P : ℝ) (Q / a : ℕ) := by
  have hQ := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)
  have ha' := Nat.pos_of_mem_divisors ha
  unfold ratio extensionCost massCost
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_min]
  exact mul_div_mul_left _ _ (by positivity)

lemma ratio_pos (hp : 0 < P) (ha : a ∈ Q.divisors) : 0 < ratio Q P a :=
  div_pos (extension_pos hp ha) (by exact_mod_cast mass_pos hp ha)

lemma ratio_le_normalizer (hp : 0 < P) (ha : a ∈ Q.divisors) :
    ratio Q P a ≤ normalizer Q P :=
  single_le_sum (f := ratio Q P) (fun _ h => (ratio_pos hp h).le) ha

lemma normalizer_pos (hQ : 0 < Q) (hp : 0 < P) : 0 < normalizer Q P :=
  (ratio_pos hp (Nat.mem_divisors_self Q hQ.ne')).trans_le
    (ratio_le_normalizer hp (Nat.mem_divisors_self Q hQ.ne'))

theorem normalized_ge (hp : 0 < P) (ha : a ∈ Q.divisors) :
    extensionCost Q P a ≤ normalized Q P a := by
  rw [normalized, mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast mass_pos hp ha : (0 : ℝ) < massCost Q P a)).mp
    (ratio_le_normalizer hp ha)

theorem normalization (hQ : 0 < Q) (hp : 0 < P) :
    ∑ a ∈ Q.divisors, extensionCost Q P a / normalized Q P a = 1 := by
  simp_rw [normalized, div_mul_eq_div_div]
  change ∑ a ∈ Q.divisors, ratio Q P a / normalizer Q P = 1
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  exact mul_inv_cancel₀ (normalizer_pos hQ hp).ne'

lemma cofactor_factors (hq : Squarefree Q) (ha : a ∈ Q.divisors) :
    (Q / a).primeFactors = Q.primeFactors \ a.primeFactors := by
  have hd := Nat.dvd_of_mem_divisors ha
  have he := Nat.prod_primeFactors_sdiff_of_squarefree hq (Nat.primeFactors_mono hd hq.ne_zero)
  rw [Nat.prod_primeFactors_of_squarefree (hq.squarefree_of_dvd hd)] at he
  rw [← he]
  exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1

/-- The generating polynomial remembers both the chosen primes and the complementary ones. -/
theorem divisor_polynomial (hq : Squarefree Q) (x y : ℝ) :
    ∑ a ∈ Q.divisors, x ^ width a * y ^ width (Q / a) = (x + y) ^ width Q := by
  have he := prod_add (fun _ : ℕ => x) (fun _ => y) Q.primeFactors
  simp only [prod_const] at he
  rw [show (x + y) ^ width Q = _ from he]
  apply sum_bij (fun a _ => a.primeFactors)
  · intro a ha
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) hq.ne_zero)
  · intro a ha b hb hab
    have ea := Nat.prod_primeFactors_of_squarefree
      (hq.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
    have eb := Nat.prod_primeFactors_of_squarefree
      (hq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
    rw [hab, eb] at ea
    exact ea.symm
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hdiv := prod_dvd_prod_of_subset s Q.primeFactors (fun p => p) hsub
    rw [Nat.prod_primeFactors_of_squarefree hq] at hdiv
    exact ⟨∏ p ∈ s, p, Nat.mem_divisors.mpr ⟨hdiv, hq.ne_zero⟩,
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)⟩
  · intro a ha
    unfold width
    rw [cofactor_factors hq ha]

theorem divisor_count (hq : Squarefree Q) : Q.divisors.card = 2 ^ width Q := by
  have h := divisor_polynomial hq 1 1
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_add_one_eq_two] at h
  exact_mod_cast h

theorem normalizer_upper (hq : Squarefree Q) (h3 : ∀ p ∈ Q.primeFactors, 3 ≤ p)
    (hp : 0 < P) : normalizer Q P ≤ 2 ^ width Q := by
  calc
    _ ≤ ∑ _a ∈ Q.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro a ha
      apply (div_le_iff₀ (by exact_mod_cast mass_pos hp ha : (0 : ℝ) < massCost Q P a)).mpr
      simpa only [one_mul] using (extension_bounds hq h3 hp ha).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, divisor_count hq]; norm_cast

#print axioms mass_bounds
#print axioms extension_bounds
#print axioms normalized_ge
#print axioms normalization
#print axioms divisor_polynomial
#print axioms normalizer_upper

end
end Erdos1183.CubicLabel
