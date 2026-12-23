import CarrierCountProbability
import CarrierCountExponent

/-!
# Probability of a failure on a large carrier

The scale condition is explicit and depends only on θ. The exponential
estimate uses the finite upper bound on the number of support sizes,
which gives a constant of 1 in front of the middle term. No regularity
of the carrier and no independence of the law is required here.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter
noncomputable section

variable {θ ε : ℝ} {X n m H : ℕ}

/-- Rate available for absorbing descriptions and summing over sizes. -/
def decay (θ : ℝ) : ℝ := -(logb 2 θ) / 4

theorem decay_pos (ht : 0 < θ) (ht' : θ < 1) : 0 < decay θ :=
  div_pos (neg_pos.mpr (logb_neg (by norm_num) ht ht')) (by norm_num)

theorem Scale.budget (h : Scale X ε) (he : 0 < ε) :
    1010 * X ≤ ε * (X:ℝ)^((26:ℝ)/25) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast h.1
  calc
    _ ≤ ε * (X:ℝ) ^ (0.009:ℝ) * X :=
      mul_le_mul_of_nonneg_right h.2 (by positivity)
    _ = ε * (X:ℝ) ^ ((0.009:ℝ) + 1) := by
      rw [rpow_add (zero_lt_one.trans_le hx),rpow_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx (by norm_num)) he.le

private theorem term_bound (h : Scale X (decay θ)) (ht : 0 < θ) (ht' : θ < 1)
    (hh : H ≤ factorCut X) (hm : supportCut X < m) :
    ((m:ℝ)+1)^(5*X*H) * θ^m ≤ (2:ℝ)^(-3 * decay θ * (X:ℝ)^((26:ℝ)/25)) := by
  have hd := decay_pos ht ht'
  have ha : ((m:ℝ)+1)^(5*X*H) ≤ (2:ℝ)^(decay θ * m) :=
    (entry_bound h.1 hh).trans
      (rpow_le_rpow_of_exponent_le (by norm_num) (h.exponent hd hm))
  have hb : θ ^ m = (2:ℝ)^((m:ℝ) * logb 2 θ) := by
    rw [← logb_pow, rpow_logb (by norm_num) (by norm_num) (by positivity)]
  calc
    _ ≤ (2:ℝ)^(decay θ * m) * θ^m := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (2:ℝ)^(-3 * decay θ * m) := by
      rw [hb,← rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      unfold decay
      ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left (supportCut_lt hm).le (by linarith))

namespace Sample

theorem sizes_card (hn : n ≤ 2^X) (M : ℕ) : (sizes n M).card ≤ 2^(X+1) := by
  have hp : 0 < (2:ℕ)^X := by positivity
  refine (card_filter_le _ _).trans ?_
  rw [card_range, pow_succ]
  omega

theorem tail_bound (h : Scale X (decay θ)) (ht : 0 < θ) (ht' : θ < 1)
    (hn : n ≤ 2^X) (hh : H ≤ factorCut X) :
    tail X H n (supportCut X) θ ≤ (2:ℝ)^(-2 * decay θ * (X:ℝ)^((26:ℝ)/25)) := by
  let D := sizes n (supportCut X)
  let z := (2:ℝ)^(-3 * decay θ * (X:ℝ)^((26:ℝ)/25))
  have hz : 0 < z := by unfold z; positivity
  calc
    _ ≤ ∑ _ ∈ D, z := sum_le_sum fun _ hm => term_bound h ht ht' hh (mem_sizes.mp hm).2
    _ = (D.card:ℝ) * z := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^(X+1) * z := mul_le_mul_of_nonneg_right
      (by exact_mod_cast sizes_card hn (supportCut X)) hz.le
    _ ≤ _ := by
      unfold z
      rw [← rpow_natCast, ← rpow_add (by norm_num : (0:ℝ) < 2)]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hx : 1 ≤ (X:ℝ) := by exact_mod_cast h.1
      linarith [h.budget (decay_pos ht ht')]

variable {Ω : Type} {A : Finset ℤ} {W : Sample Ω A} {ℓ r : ℕ} {piBound : ℝ}

/-- The quantitative three-term inequality for failure of the tests.
Any event implying such a failure satisfies the same bound by Sample.mono. -/
theorem Tests.probability (h : W.Tests X (factorCut X) (supportCut X) ℓ r piBound θ)
    (hx : Scale X (decay θ)) (hA : A.card ≤ 2^X) (hl : 2 ≤ ℓ)
    (hp : 0 ≤ piBound) (ht : 0 < θ) (ht' : θ < 1) :
    W.prob (Failure X (factorCut X) (supportCut X) ℓ r) ≤
      (A.card:ℝ)^2 * piBound + (2:ℝ)^(-2 * decay θ * (X:ℝ)^((26:ℝ)/25)) +
        (A.card:ℝ)^(4*r+1) * θ^(r^2) := by
  refine (h.failure_bound hA (factorCut_pos hx.1) hl hp ht.le).trans ?_
  exact add_le_add (add_le_add le_rfl (tail_bound hx ht ht' hA le_rfl)) le_rfl

/-- The lower threshold for X depends only on θ. -/
theorem eventually_probability (ht : 0 < θ) (ht' : θ < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ {Ω : Type} {A : Finset ℤ} (W : Sample Ω A)
      {ℓ r : ℕ} {piBound : ℝ}, A.card ≤ 2^X → 2 ≤ ℓ → 0 ≤ piBound →
      W.Tests X (factorCut X) (supportCut X) ℓ r piBound θ →
      W.prob (Failure X (factorCut X) (supportCut X) ℓ r) ≤
        (A.card:ℝ)^2 * piBound + (2:ℝ)^(-2 * decay θ * (X:ℝ)^((26:ℝ)/25)) +
          (A.card:ℝ)^(4*r+1) * θ^(r^2) := by
  filter_upwards [eventually_scale (decay_pos ht ht')] with X hx
  intro Ω A W ℓ r piBound hA hl hp h
  exact h.probability hx hA hl hp ht ht'

end Sample
end
end CarrierCount

#print axioms CarrierCount.Sample.Tests.probability
#print axioms CarrierCount.Sample.eventually_probability