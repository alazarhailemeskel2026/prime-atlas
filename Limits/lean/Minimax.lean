import OptMeanCoins
import OptMain
set_option autoImplicit false

/-!
The complete comparison for four bits of one-way communication.
The target x is independent of the shared seed. All expectations
are finite sums, multiplied by the denominators.
-/
namespace Cube.Optimal
open Cube.Simplex Cube.SharedCoins
variable {n : Nat}

theorem best_pair (f : Reader) :
    688 ≤ holes14 f ∧ 56768 ≤ totalError f ∧
    (holes14 f = 688 ↔ totalError f = 56768) ∧
    (holes14 f = 688 ↔ Equidistant (parityCode f)) ∧
    (holes14 f = 688 → ∀ d, histogram f d = optimumHist d) := by
  have h := mean_optimal lower14 f
  have e := equality14 f
  exact ⟨lower14 f, h.1, e.trans h.2.symm, e, fun a => hist_eq f (e.mp a)⟩

theorem example_pair :
    holes14 forecast = 688 ∧ totalError forecast = 56768 :=
  ⟨puncturedHoles, mean_explicit⟩

theorem optimal_random (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s) (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ x, ∀ y, sum 14 (fun s =>
      p * mistakes (nearestWriter forecast s) (translatedReader forecast s) y +
      q * failure (nearestWriter forecast s) (translatedReader forecast s) y)
       * sum n w ≤ 16384 * (p * weightedError w a b x + q * weighted w a b x) := by
  obtain ⟨x,h⟩ := weighted_worst lower14 w a b hw p q hp hq
  exact ⟨x,fun y => by rw [translation_weighted]; exact h⟩

theorem minimax_misses (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s) :
    ∃ x, 43 * sum n w ≤ 1024 * weighted w a b x := by
  obtain ⟨x,h⟩ := weighted_worst lower14 w a b hw 0 1 (by decide) (by decide)
  refine ⟨x, ?_⟩
  simp only [Int.one_mul, Int.zero_mul, Int.zero_add] at h
  omega

theorem minimax_mean (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s) :
    ∃ x, 887 * sum n w ≤ 256 * weightedError w a b x :=
  mean_worst lower14 w a b hw

#print axioms best_pair
#print axioms example_pair
#print axioms optimal_random
#print axioms minimax_misses
#print axioms minimax_mean
end Cube.Optimal
