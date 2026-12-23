import WeightStabilitySharpCount
import WeightStability

/-!
# A zero-error bound near a full progression

For every finite poset with positive integer weights, let z count the
support, l the terms of a longest progression, and h the ideals. If
64(z-l) ≤ z then h ≤ 2^l. The sharper antichain estimate gives the
same conclusion under the weaker sufficient condition 52(z-l) ≤ z+43.

Combining this finite inequality with the coarse bound gives progression
stability with an absolute cutoff in the near-full case, independent of
the requested coefficient on z-l.
-/

set_option autoImplicit false
namespace WeightStabilitySharp
open Finset WeightedPoset WeightEqual
open WeightStability (length_le length_gap coarse_uniform)

theorem pow_iff_log {h l : ℕ} (hh : 0 < h) :
    h ≤ 2^l ↔ Real.logb 2 h ≤ (l : ℝ) := by
  have hpow : Real.logb 2 ((2 : ℝ)^l) = (l : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [← hpow, Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr hh) (by positivity)]
  norm_cast

variable {P : Type} [PartialOrder P] [Fintype P] {a : P → ℕ} {b g l : ℕ}

/-- The exact exponential bound obtained using the improved matching
estimate m ≥ z+9-10Δ and the two trace tails. -/
theorem count_sharp (ha : ∀ x, 0 < a x) (hp : Longest (support a) b g l)
    (hk : 52*((support a).card - l) ≤ (support a).card + 43) :
    (ideals P).card ≤ 2^l := by
  classical
  let k := (support a).card - l
  have hz := length_le hp
  have hn := (support_bounds a ha).1
  by_cases hl : (support a).card ≤ l
  · exact (support_bounds a ha).2.2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra h
  have hh : 0 < (ideals P).card := card_pos.mpr ⟨∅, empty_ideal⟩
  have hlarge := lt_of_not_ge (mt (pow_iff_log (l := l) hh).mpr h)
  have hδ : deficit a < (k : ℝ) := by
    unfold deficit k
    rw [Nat.cast_sub hz]
    linarith only [hlarge]
  have hks : 10*(k : ℝ) ≤ ((support a).card : ℝ) + 9 := by
    have hnat : 10*k ≤ (support a).card + 9 := by unfold k; omega
    exact_mod_cast hnat
  obtain ⟨U, d, hu, _, hd, he, hm⟩ :=
    dominant_strong ha (by linarith only [hδ, hks])
  have hdif : (support a).card + 9 ≤ U.card + 10*k := by
    have hm' : ((support a).card : ℝ) + 9 ≤ (U.card : ℝ) + 10*(k : ℝ) := by
      linarith only [hm, hδ]
    exact_mod_cast hm'
  apply h
  refine count_of_antichain ha hu hd he hp ?_
  have hu' := U.card_le_univ
  unfold k at hdif
  omega

/-- Uniform near-full regime with no error in the exponent. -/
theorem sharp64 (ha : ∀ x, 0 < a x) (hp : Longest (support a) b g l)
    (hk : 64*((support a).card - l) ≤ (support a).card) :
    (ideals P).card ≤ 2^l := count_sharp ha hp (by omega)

theorem log_sharp64 (ha : ∀ x, 0 < a x) (hp : Longest (support a) b g l)
    (hk : 64*((support a).card - l) ≤ (support a).card) :
    Real.logb 2 (ideals P).card ≤ (l : ℝ) :=
  (pow_iff_log (card_pos.mpr ⟨∅, empty_ideal⟩)).mp (sharp64 ha hp hk)

/-- A second derivation of stability from the trace inequality and the
uniform coarse bound alone. -/
theorem stability (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Type) [PartialOrder P] [Fintype P] (a : P → ℕ),
      (∀ x, 0 < a x) → ∀ b g l : ℕ, Longest (support a) b g l →
      Real.logb 2 (ideals P).card ≤
        (l : ℝ) + α * (((support a).card : ℝ) - l) + C := by
  have hγ : 0 < α/64 := by positivity
  obtain ⟨C, hc, hg⟩ := coarse_uniform (α/64) hγ
  refine ⟨C, hc, ?_⟩
  intro P _ _ a ha b g l hp
  by_cases h : 64*((support a).card - l) ≤ (support a).card
  · exact (log_sharp64 ha hp h).trans ((le_add_of_nonneg_right
      (mul_nonneg hα.le (length_gap hp))).trans (le_add_of_nonneg_right hc))
  · have hm : ((support a).card : ℝ) ≤ 64 * (((support a).card - l : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_not_ge h).le
    rw [Nat.cast_sub (length_le hp)] at hm
    have hcost := mul_le_mul_of_nonneg_left hm hγ.le
    rw [← mul_assoc, div_mul_cancel₀ α (by norm_num : (64 : ℝ) ≠ 0)] at hcost
    exact (hg P a ha b g l hp).trans (add_le_add (add_le_add le_rfl hcost) le_rfl)

#print axioms count_sharp
#print axioms sharp64
#print axioms log_sharp64
#print axioms stability
end WeightStabilitySharp
