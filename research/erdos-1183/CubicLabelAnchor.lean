import CubicLabelFour
import CubicLabelCompact
import CubicLabelCubes

/-!
# Extensions through a prescribed anchor and divisor

The theorem counts distinct word pairs, allowing both the start and
the step to vary and allowing the anchor at any prescribed position.
Intersecting the two slope estimates gives exactly the minimum in W.
The factor outside W is bounded independently of Q, P and the divisor
by `2^20 (L+1)^26`. A preceding record can restrict the family further.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

open Finset

variable {Q P a L i : ℕ} {α : Type*}

lemma extension_min {s b : ℕ} (ha : a ∈ Q.divisors)
    (h₁ : s ≤ b * (Q * a ^ 2)) (h₂ : s * 3 ^ width a ≤ b * (Q ^ 2 * a * P)) :
    (s : ℝ) ≤ b * extensionCost Q P a := by
  have he : Q ^ 2 * a * P = Q * a ^ 2 * ((Q / a) * P) := by
    calc
      _ = Q * a * (a * (Q / a)) * P := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]; ring
      _ = _ := by ring
  rw [he] at h₂
  unfold extensionCost
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), mul_one]
  apply le_min
  · exact_mod_cast h₁
  · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast h₂

theorem anchor_sites (hq : Squarefree Q) (h3 : ∀ p ∈ Q.primeFactors, p % 3 = 1)
    (hp : 0 < P) (ha : a ∈ Q.divisors) (hi : i < L)
    (S : Finset α) (start step : α → ℕ)
    (hL : ∀ u ∈ S, level Q (step u) = a)
    (hs : ∀ u ∈ S, ∀ v ∈ S,
      pair Q P (start u + i * step u) = pair Q P (start v + i * step v))
    (hinj : ∀ u ∈ S, ∀ v ∈ S,
      (∀ z < L, pair Q P (start u + z * step u) = pair Q P (start v + z * step v)) → u = v) :
    (S.card : ℝ) ≤ anchorLoss L * extensionCost Q P a := by
  have hQ := Nat.pos_of_ne_zero hq.ne_zero
  have hj : ∀ u ∈ S, ∀ v ∈ S, level Q (step u) = level Q (step v) →
      (∀ z < L, pair Q P (start u + z * step u) = pair Q P (start v + z * step v)) → u = v :=
    fun u hu v hv _ => hinj u hu v hv
  apply extension_min ha
  · exact anchor_word_count hq hp hi S start step hs (compact_cost ha P S start step hL) hj
  · have hb := anchor_word_count hq hp hi S start step hs (direct_cost hQ hp S start step) hj
    have hc := (cube_bound hq h3 ha S step hL).trans (Nat.totient_le _)
    calc
      _ ≤ anchorLoss L * (Q ^ 2 * (cubeSet Q S step).card * P) * 3 ^ width a :=
        Nat.mul_le_mul_right _ hb
      _ = anchorLoss L * (Q ^ 2 * ((cubeSet Q S step).card * 3 ^ width a) * P) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))

theorem anchorLoss_le (L : ℕ) : anchorLoss L ≤ 2 ^ 20 * (L + 1) ^ 26 := by
  apply (Nat.mul_le_mul_left (radius L ^ 2) (wordLoss_le L)).trans
  unfold radius
  rw [mul_left_comm, ← pow_mul, ← pow_add]

#print axioms anchor_sites
#print axioms anchorLoss_le

end Erdos1183.CubicLabel
