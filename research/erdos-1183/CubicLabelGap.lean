import CubicLabelSaving
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Logarithmic costs and the cumulative gap

A valid stage is squarefree with all primes congruent to one modulo
three. The stage uses exactly the ceiling in the paper. The finite gap
bound charges any exceptional stages by their prime counts and retains
the full saving from a chosen good stage. Summations use base two.
No growth or existence assertion for the sequence of moduli is needed.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

open Finset Real
noncomputable section

structure Valid (Q : ℕ) : Prop where
  sq : Squarefree Q
  prime : ∀ p ∈ Q.primeFactors, p % 3 = 1

structure Large (Q : ℕ) : Prop where
  prime : ∀ p ∈ Q.primeFactors, 2 ^ 80 ≤ p
  count : 32 ≤ width Q

def mesh (Q : ℕ) : ℕ := bins (width Q)

def logWeight (Q a : ℕ) : ℝ := logb 2 (normalized Q (mesh Q) a)

def logMass (Q a : ℕ) : ℝ := logb 2 (massCost Q (mesh Q) a)

def logRatio (Q : ℕ) : ℝ := logb 2 (normalizer Q (mesh Q))

variable {Q a : ℕ}

lemma Valid.pos (hq : Valid Q) : 0 < Q := Nat.pos_of_ne_zero hq.sq.ne_zero

lemma Valid.prime_min (hq : Valid Q) (p : ℕ) (hp : p ∈ Q.primeFactors) : 3 ≤ p := by
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  have := hq.prime p hp
  omega

lemma Valid.coprime (hq : Valid Q) : Q.Coprime 6 := by
  have h₂ : ¬2 ∣ Q := fun h =>
    (by decide : ¬3 ≤ (2 : ℕ)) (hq.prime_min 2
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hq.sq.ne_zero⟩))
  have h₃ : ¬3 ∣ Q := fun h =>
    (by decide : (3 : ℕ) % 3 ≠ 1) (hq.prime 3
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hq.sq.ne_zero⟩))
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr h₂).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm

lemma mesh_pos (Q : ℕ) : 0 < mesh Q := bins_pos _

lemma Valid.width_le (hq : Valid Q) : (width Q : ℝ) ≤ logb 2 Q := by
  have ht : 2 ^ width Q ≤ Q :=
    prime_product_lower hq.sq (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      (Nat.mem_divisors_self Q hq.sq.ne_zero)
  have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
    (show (2 : ℝ) ^ width Q ≤ Q by exact_mod_cast ht)
  rwa [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h

lemma Valid.logRatio_upper (hq : Valid Q) : logRatio Q ≤ width Q := by
  have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (normalizer_pos hq.pos (mesh_pos Q)) (normalizer_upper hq.sq hq.prime_min (mesh_pos Q))
  rwa [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h

theorem logRatio_saving (hq : Valid Q) (hl : Large Q) :
    logRatio Q ≤ -(width Q : ℝ) / 16 :=
  (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (normalizer_pos hq.pos (mesh_pos Q))).mpr (binary_saving hq.sq hl.prime hl.count)

lemma logWeight_split (ha : a ∈ Q.divisors) : logWeight Q a = logMass Q a + logRatio Q := by
  have hQ := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)
  have hm : (0 : ℝ) < massCost Q (mesh Q) a := by exact_mod_cast mass_pos (mesh_pos Q) ha
  exact logb_mul hm.ne' (normalizer_pos hQ (mesh_pos Q)).ne'

theorem logMass_bounds (ha : a ∈ Q.divisors) :
    logb 2 Q ≤ logMass Q a ∧ logMass Q a ≤ 3 * logb 2 Q := by
  have hQ := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)
  obtain ⟨h₁,h₂⟩ := mass_bounds (mesh_pos Q) ha
  have hx : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hm : (0 : ℝ) < massCost Q (mesh Q) a := by exact_mod_cast mass_pos (mesh_pos Q) ha
  refine ⟨logb_le_logb_of_le (by norm_num) hx (by exact_mod_cast h₁), ?_⟩
  have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm
    (show (massCost Q (mesh Q) a : ℝ) ≤ (Q : ℝ) ^ 3 by exact_mod_cast h₂)
  rw [logb_pow] at h
  norm_num at h
  exact h

theorem logWeight_bounds (hq : Valid Q) (ha : a ∈ Q.divisors) :
    0 ≤ logWeight Q a ∧ logWeight Q a ≤ 4 * logb 2 Q := by
  constructor
  · exact logb_nonneg (by norm_num) ((extension_bounds hq.sq hq.prime_min
      (mesh_pos Q) ha).1.trans (normalized_ge (mesh_pos Q) ha))
  · rw [logWeight_split ha]
    linarith [(logMass_bounds ha).2, hq.logRatio_upper, hq.width_le]

variable {ι : Type*} {q levelAt : ι → ℕ}

theorem cumulative_bounds (S : Finset ι) (hq : ∀ x ∈ S, Valid (q x))
    (ha : ∀ x ∈ S, levelAt x ∈ (q x).divisors) :
    0 ≤ ∑ x ∈ S, logWeight (q x) (levelAt x) ∧
      (∑ x ∈ S, logWeight (q x) (levelAt x)) ≤ 4 * ∑ x ∈ S, logb 2 (q x) := by
  rw [mul_sum]
  exact ⟨sum_nonneg fun x hx => (logWeight_bounds (hq x hx) (ha x hx)).1,
    sum_le_sum fun x hx => (logWeight_bounds (hq x hx) (ha x hx)).2⟩

theorem cumulative_identity (S : Finset ι)
    (ha : ∀ x ∈ S, levelAt x ∈ (q x).divisors) :
    (∑ x ∈ S, logWeight (q x) (levelAt x)) - (∑ x ∈ S, logMass (q x) (levelAt x))
      = ∑ x ∈ S, logRatio (q x) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [logWeight_split (ha x hx), add_sub_cancel_left]

/-- F is a finite set containing every exceptional stage of S.
Retain the saving of the specified nonexceptional stage y. -/
theorem cumulative_gap (S F : Finset ι) (hq : ∀ x ∈ S, Valid (q x))
    (ha : ∀ x ∈ S, levelAt x ∈ (q x).divisors)
    (hl : ∀ x ∈ S, x ∉ F → Large (q x)) {y : ι} (hy : y ∈ S) (hy' : y ∉ F) :
    (∑ x ∈ S, logWeight (q x) (levelAt x)) - (∑ x ∈ S, logMass (q x) (levelAt x))
      ≤ (∑ x ∈ F, (width (q x) : ℝ)) - width (q y) / 16 := by
  classical
  have hrest : (∑ x ∈ S.erase y, logRatio (q x)) ≤ ∑ x ∈ F, (width (q x) : ℝ) := by
    calc
      _ ≤ ∑ x ∈ S.erase y, if x ∈ F then (width (q x) : ℝ) else 0 := by
        apply sum_le_sum
        intro x hx
        have hs := (mem_erase.mp hx).2
        by_cases hf : x ∈ F
        · rw [if_pos hf]
          exact (hq x hs).logRatio_upper
        · rw [if_neg hf]
          apply (logRatio_saving (hq x hs) (hl x hs hf)).trans
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
            (by norm_num)
      _ = ∑ x ∈ (S.erase y).filter (· ∈ F), (width (q x) : ℝ) := (sum_filter _ _).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => Nat.cast_nonneg _)
  rw [cumulative_identity S ha, ← sum_erase_add _ _ hy, sub_eq_add_neg, ← neg_div]
  exact add_le_add hrest (logRatio_saving (hq y hy) (hl y hy hy'))

#print axioms logRatio_saving
#print axioms cumulative_bounds
#print axioms cumulative_identity
#print axioms cumulative_gap

end
end Erdos1183.CubicLabel
