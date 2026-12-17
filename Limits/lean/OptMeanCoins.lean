import OptMean
import ExtendRandom
set_option autoImplicit false

/-!
# Shared randomness, expected errors and the five-error threshold

The nearest rule maximizes the negative distance and breaks ties
deterministically. Its uniform random translate achieves the same
distribution on every input. The lower bound permits an arbitrary
finite seed space with nonnegative integer weights. Multiplying
through by the total weight covers all finite rational laws.
-/
namespace Cube.Optimal
open Cube.Simplex Cube.SharedCoins
variable {n : Nat}

def mistakes (a : Writer) (b : Reader) (x : W 14) : Int := dist x (b (a x))

def weightedError (w : W n → Int) (a : W n → Writer) (b : W n → Reader) (x : W 14) :=
  sum n (fun s => w s * mistakes (a s) (b s) x)

def nearestWriter (f : Reader) (s x : W 14) : W 4 :=
  best 4 (fun i => -(dist (shift x s) (f i) : Int))

theorem translated_nearest (f : Reader) (s x : W 14) :
    dist x (translatedReader f s (nearestWriter f s x)) = nearest f (shift x s) := by
  unfold translatedReader
  rw [shift_dist]
  have lo := nearest_le f (shift x s) (nearestWriter f s x)
  obtain ⟨j,hj⟩ := nearest_hit f (shift x s)
  have hi : -(dist (shift x s) (f j) : Int) ≤
      -(dist (shift x s) (f (nearestWriter f s x)) : Int) :=
    best_max (fun i => -(dist (shift x s) (f i) : Int)) j
  omega

theorem translation_hist (x : W 14) (d : Nat) :
    sum 14 (fun s => ind (dist x (translatedReader forecast s
      (nearestWriter forecast s x)) = d)) = optimumHist d := by
  simp only [translated_nearest]
  rw [shift_sum x (fun y => ind (nearest forecast y = d))]
  exact explicit_histogram d

theorem translation_mean (x : W 14) :
    sum 14 (fun s => mistakes (nearestWriter forecast s) (translatedReader forecast s) x) =
      56768 := by
  simp only [mistakes, translated_nearest]
  rw [shift_sum x (fun y => (nearest forecast y : Int))]
  exact mean_explicit

theorem translation_failure (x : W 14) :
    sum 14 (fun s => failure (nearestWriter forecast s) (translatedReader forecast s) x) =
      688 := by
  simp only [SharedCoins.failure, translated_nearest]
  rw [shift_sum x (fun y => ind (5 ≤ nearest forecast y)), nearest_holes]
  exact puncturedHoles

theorem error_average (lower : ∀ f : Reader, 688 ≤ holes14 f)
    (w : W n → Int) (a : W n → Writer) (b : W n → Reader) (hw : ∀ s, 0 ≤ w s) :
    56768 * sum n w ≤ sum 14 (weightedError w a b) := by
  unfold weightedError
  rw [sum_comm, Int.mul_comm, ← sum_mul]
  apply sum_le
  intro s
  rw [mul_sum]
  apply Int.mul_le_mul_of_nonneg_left _ (hw s)
  refine Int.le_trans (mean_optimal lower (b s)).1 ?_
  apply sum_le
  intro x
  exact Int.ofNat_le.mpr (nearest_le (b s) x (a s x))

/-- For every nonnegative pair of loss weights, some fixed input costs
at least the translated rule's loss. The hard input may depend on the
weights and on the randomized scheme. -/
theorem weighted_worst (lower : ∀ f : Reader, 688 ≤ holes14 f)
    (w : W n → Int) (a : W n → Writer) (b : W n → Reader) (hw : ∀ s, 0 ≤ w s)
    (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ x, (p*56768 + q*688) * sum n w ≤
      16384 * (p * weightedError w a b x + q * weighted w a b x) := by
  let cost (x : W 14) := p * weightedError w a b x + q * weighted w a b x
  have h := Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left (error_average lower w a b hw) hp)
    (Int.mul_le_mul_of_nonneg_left (averageLower w a b hw (fun s => lower (b s))) hq)
  have total : (p*56768 + q*688) * sum n w ≤ sum 14 cost := by
    unfold cost
    rw [sum_add, mul_sum, mul_sum, Int.add_mul, Int.mul_assoc, Int.mul_assoc q]
    exact h
  refine ⟨best 14 cost, Int.le_trans total ?_⟩
  have v : sum 14 cost ≤ sum 14 (fun _ => cost (best 14 cost)) :=
    sum_le (fun x => best_max cost x)
  rw [sum_const] at v
  exact v

theorem mean_worst (lower : ∀ f : Reader, 688 ≤ holes14 f)
    (w : W n → Int) (a : W n → Writer) (b : W n → Reader) (hw : ∀ s, 0 ≤ w s) :
    ∃ x, 887 * sum n w ≤ 256 * weightedError w a b x := by
  obtain ⟨x,h⟩ := weighted_worst lower w a b hw 1 0 (by decide) (by decide)
  refine ⟨x, ?_⟩
  simp only [Int.one_mul, Int.zero_mul, Int.add_zero] at h
  omega

/-- The same encoder and decoder attain all these lower bounds. -/
theorem translation_weighted (x : W 14) (p q : Int) :
    sum 14 (fun s =>
      p * mistakes (nearestWriter forecast s) (translatedReader forecast s) x +
      q * failure (nearestWriter forecast s) (translatedReader forecast s) x) =
      p*56768 + q*688 := by
  rw [sum_add, mul_sum, mul_sum, translation_mean, translation_failure]

#print axioms translated_nearest
#print axioms translation_hist
#print axioms translation_mean
#print axioms translation_failure
#print axioms weighted_worst
#print axioms mean_worst
#print axioms translation_weighted
end Cube.Optimal
