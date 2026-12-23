import CarrierCountTail

/-!
# Rates for the sparse and conditional applications

If the progression probability is at most 2^(-10X) and each row
of a full rectangle gains at least 20X bits, all three terms fit in
2^(-5X) in total. The progression hypothesis can come from independent
sparse sampling or a separate estimate on the pilot.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter
noncomputable section

variable {X n ℓ r : ℕ} {piBound θ : ℝ}

private theorem carrier_power (hn : n ≤ 2^X) (k : ℕ) :
    (n:ℝ)^k ≤ (2:ℝ)^((X:ℝ)*k) := by
  rw [← Nat.cast_mul, rpow_natCast, pow_mul]
  exact_mod_cast Nat.pow_le_pow_left hn k

theorem progression_rate (hn : n ≤ 2^X) (hp : 0 ≤ piBound) (ha : piBound ≤ (2:ℝ)^(-10*(X:ℝ))) :
    (n:ℝ)^2 * piBound ≤ (2:ℝ)^(-8*(X:ℝ)) := by
  refine (mul_le_mul (carrier_power hn 2) ha hp (by positivity)).trans_eq ?_
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1
  push_cast
  ring

theorem pair_rate (hn : n ≤ 2^X) (ht : 0 < θ) (hr : 1 ≤ r)
    (hs : 20 * (X:ℝ) ≤ -(logb 2 θ) * r) :
    (n:ℝ)^(4*r+1) * θ^(r^2) ≤ (2:ℝ)^(-8*(X:ℝ)) := by
  refine (mul_le_mul_of_nonneg_right (carrier_power hn (4*r+1)) (by positivity :
    0 ≤ θ^(r^2))).trans ?_
  have ht' : θ^(r^2) = (2:ℝ)^(((r^2:ℕ):ℝ) * logb 2 θ) := by
    rw [← logb_pow, rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [ht',← rpow_add (by norm_num : (0:ℝ)<2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) X)]

theorem tail_rate (hx : Scale X (decay θ)) (ht : 0 < θ) (ht' : θ < 1) :
    (2:ℝ)^(-2 * decay θ * (X:ℝ)^((26:ℝ)/25)) ≤ (2:ℝ)^(-8*(X:ℝ)) := by
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [hx.budget (decay_pos ht ht'),Nat.cast_nonneg (α := ℝ) X]

private theorem three_rates (hX : 1 ≤ X) :
    (2:ℝ)^(-8*(X:ℝ)) + (2:ℝ)^(-8*(X:ℝ)) + (2:ℝ)^(-8*(X:ℝ)) ≤
      (2:ℝ)^(-5*(X:ℝ)) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hp : 3 ≤ (2:ℝ)^((3:ℝ)*X) := by
    calc
      _ ≤ (2:ℝ)^((2:ℕ):ℝ) := by rw [rpow_natCast]; norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  calc
    _ = 3 * (2:ℝ)^(-8*(X:ℝ)) := by ring
    _ ≤ (2:ℝ)^((3:ℝ)*X) * (2:ℝ)^(-8*(X:ℝ)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [← rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring

variable {Ω : Type} {A : Finset ℤ} {W : Sample Ω A}

/-- A uniform bound allowing arbitrary dependence between the three types. -/
theorem Sample.Tests.small (h : W.Tests X (factorCut X) (supportCut X) ℓ r piBound θ)
    (hx : Scale X (decay θ)) (hA : A.card ≤ 2^X) (hl : 2 ≤ ℓ) (hr : 1 ≤ r)
    (hp : 0 ≤ piBound) (ht : 0 < θ) (ht' : θ < 1)
    (ha : piBound ≤ (2:ℝ)^(-10*(X:ℝ))) (hs : 20 * (X:ℝ) ≤ -(logb 2 θ) * r) :
    W.prob (Failure X (factorCut X) (supportCut X) ℓ r) ≤ (2:ℝ)^(-5*(X:ℝ)) := by
  refine (h.probability hx hA hl hp ht ht').trans ?_
  exact (add_le_add (add_le_add (progression_rate hA hp ha) (tail_rate hx ht ht'))
    (pair_rate hA ht hr hs)).trans (three_rates hx.1)

/-- Rectangle length for the conditional sign law. -/
def rectangleSize (X : ℕ) (q : ℝ) : ℕ := ⌈(100 / logb 2 (1/q)) * X⌉₊

theorem rectangle_rate (hX : 1 ≤ X) (ht : 0 < θ) (ht' : θ < 1) :
    1 ≤ rectangleSize X θ ∧ 20 * (X:ℝ) ≤ -(logb 2 θ) * rectangleSize X θ := by
  have hp := neg_pos.mpr (logb_neg (by norm_num : (1:ℝ)<2) ht ht')
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hc : (100 / (-logb 2 θ)) * X ≤ (rectangleSize X θ:ℝ) := by
    unfold rectangleSize
    rw [one_div, logb_inv]
    exact Nat.le_ceil _
  have hs : 100 * (X:ℝ) ≤ -(logb 2 θ) * rectangleSize X θ := by
    rw [div_mul_eq_mul_div] at hc
    exact (div_le_iff₀' hp).mp hc
  have hr : 0 < (rectangleSize X θ:ℝ) := lt_of_lt_of_le (by positivity) hc
  exact ⟨Nat.cast_pos.mp hr,by linarith⟩

/-- For a pilot with AP bound 2^(-aℓ), take ℓ ≥ cX and ac ≥ 20. -/
theorem Sample.Tests.conditional {a c : ℝ}
    (h : W.Tests X (factorCut X) (supportCut X) ℓ (rectangleSize X θ)
      ((2:ℝ)^(-(a * ℓ))) θ)
    (hx : Scale X (decay θ)) (hA : A.card ≤ 2^X) (hl : 2 ≤ ℓ)
    (ht : 0 < θ) (ht' : θ < 1) (ha : 0 < a) (hac : 20 ≤ a*c)
    (hc : c * X ≤ ℓ) :
    W.prob (Failure X (factorCut X) (supportCut X) ℓ (rectangleSize X θ)) ≤
      (2:ℝ)^(-5*(X:ℝ)) := by
  obtain ⟨hr,hs⟩ := rectangle_rate hx.1 ht ht'
  refine h.small hx hA hl hr (by positivity) ht ht' ?_ hs
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left hc ha.le
  have h₂ := mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg (α := ℝ) X)
  linarith [Nat.cast_nonneg (α := ℝ) X]

/-- A sufficient retention probability when sampling independently. -/
def sparseRate (η : ℝ) := (2:ℝ)^(-(20 / η))

theorem sparseRate_bounds {η : ℝ} (he : 0 < η) :
    0 < sparseRate η ∧ sparseRate η < 1 := by
  unfold sparseRate
  have hn : -(20/η) < 0 := neg_neg_of_pos (by positivity)
  exact ⟨by positivity,rpow_lt_one_of_one_lt_of_neg (by norm_num) hn⟩

theorem Sample.Tests.sparse {η : ℝ} (he : 0 < η) (he' : η ≤ 1)
    (h : W.Tests X (factorCut X) (supportCut X) ℓ (100*X)
      ((sparseRate η)^ℓ) (sparseRate η))
    (hx : Scale X (decay (sparseRate η))) (hA : A.card ≤ 2^X) (hl : 2 ≤ ℓ)
    (hc : η * X / 2 ≤ ℓ) :
    W.prob (Failure X (factorCut X) (supportCut X) ℓ (100*X)) ≤
      (2:ℝ)^(-5*(X:ℝ)) := by
  obtain ⟨ht,ht'⟩ := sparseRate_bounds he
  have hx' := hx.1
  refine h.small hx hA hl (by omega) (by positivity) ht ht' ?_ ?_
  · unfold sparseRate
    rw [← rpow_natCast,← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [neg_mul,neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,le_div_iff₀ he]
    linarith
  · unfold sparseRate
    rw [logb_rpow (by norm_num) (by norm_num),neg_neg,div_mul_eq_mul_div,le_div_iff₀ he]
    push_cast
    linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) X),
      Nat.cast_nonneg (α := ℝ) X]

end
end CarrierCount

#print axioms CarrierCount.Sample.Tests.small
#print axioms CarrierCount.Sample.Tests.conditional
#print axioms CarrierCount.Sample.Tests.sparse