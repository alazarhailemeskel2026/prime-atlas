import WeightEqualForced
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Equal weights and overlap in a positive-integer weighted poset

The deficit is the number of distinct ideal weights minus the base-two
logarithm of the number of ideals. The main theorem gives an antichain
of size at least z - 12Δ whenever 12Δ < z. It includes the common step,
occurrence in the support, the bound on free members for every lighter
element, identification of longest steps when the antichain is large
enough, and the exceptional-assignment count.

The matching argument keeps the exact cardinality of the unmatched set.
Using 3^5 ≤ 2^8 this yields the stronger lower bound z + 9 - 10Δ. All
counting statements on a given antichain hold separately, without a
small-deficit hypothesis. This module proves the equal-weight part of
progression stability and makes no probabilistic assumptions.
-/

set_option autoImplicit false

namespace WeightEqual
open Finset WeightedPoset

private theorem log_three : 5 * Real.logb 2 3 ≤ 8 := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 ^ (5 : ℕ))
    (by norm_num : (3 : ℝ) ^ (5 : ℕ) ≤ 2 ^ (8 : ℕ))
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  norm_num at h
  exact h

/-- A loss of 2 - log₂ 3 for every pair in a matching. -/
theorem log_count {h m r : ℕ} (hh : 0 < h) (hc : h ≤ 3 ^ r * 2 ^ m) :
    Real.logb 2 h ≤ (r : ℝ) * Real.logb 2 3 + m := by
  have hc' : (h : ℝ) ≤ (3 : ℝ) ^ r * (2 : ℝ) ^ m := by exact_mod_cast hc
  have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hh) hc'
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at he
  exact he

variable {P : Type} [PartialOrder P] [Fintype P] {a : P → ℕ}

/-- Δ, including the one-unit loss from the empty ideal. -/
noncomputable def deficit (a : P → ℕ) : ℝ :=
  ((support a).card : ℝ) - Real.logb 2 (ideals P).card

theorem deficit_one (ha : ∀ x, 0 < a x) : 1 ≤ deficit a := by
  have hh : 0 < (ideals P).card := card_pos.mpr ⟨∅, empty_ideal⟩
  have ht := (support_bounds a ha).2.2
  have hc : (ideals P).card ≤ 3 ^ (0 : ℕ) * 2 ^ Fintype.card P := by simpa using ht
  have he := log_count hh hc
  have hz : (Fintype.card P : ℝ) + 1 ≤ (support a).card := by
    exact_mod_cast (support_bounds a ha).1
  rw [Nat.cast_zero, zero_mul, zero_add] at he
  unfold deficit
  linarith only [he, hz]

/-- A common witness for the assignment count, the matching loss and the
lower bound on the number of unmatched elements. -/
theorem matching_deficit (ha : ∀ x, 0 < a x) :
    ∃ U : Finset P, ∃ r : ℕ, AC U ∧ Fintype.card P = U.card + 2 * r ∧
      (ideals P).card ≤ 3 ^ r * 2 ^ U.card ∧
      (2 - Real.logb 2 3) * (r : ℝ) + 1 ≤ deficit a ∧
      ((support a).card : ℝ) + 4 - 5 * deficit a ≤ (U.card : ℝ) := by
  obtain ⟨U, r, hu, hn, hc⟩ := matching_antichain P
  have hh : 0 < (ideals P).card := card_pos.mpr ⟨∅, empty_ideal⟩
  have he := log_count hh hc
  have hz : (U.card : ℝ) + 2 * (r : ℝ) + 1 ≤ (support a).card := by
    have hh' := (support_bounds a ha).1
    rw [hn] at hh'
    exact_mod_cast hh'
  refine ⟨U, r, hu, hn, hc, ?_, ?_⟩
  · unfold deficit
    linarith only [he, hz]
  · have hr := mul_le_mul_of_nonneg_left log_three (show (0 : ℝ) ≤ r by positivity)
    unfold deficit
    linarith only [he, hz, hr]

/-- The strengthened estimate before rounding to the manuscript constant. -/
theorem dominant_strong (ha : ∀ x, 0 < a x)
    (hsmall : 10 * deficit a < ((support a).card : ℝ) + 9) :
    ∃ U : Finset P, ∃ d : ℕ, AC U ∧ U.Nonempty ∧ 0 < d ∧
      (∀ y ∈ U, a y = d) ∧ ((support a).card : ℝ) + 9 - 10 * deficit a ≤ (U.card : ℝ) := by
  obtain ⟨T, _, ht, _, _, _, hsize⟩ := matching_deficit ha
  have hz : (1 : ℝ) ≤ (support a).card := by
    have hn := (support_bounds a ha).1
    exact_mod_cast (show 1 ≤ (support a).card by omega)
  have ht' : T.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (show (0 : ℝ) < T.card by linarith only [hz, hsmall, hsize]))
  obtain ⟨U, _, d, hd, hu, he, hc⟩ := minimum_antichain ha ht ht'
  have hc' : 2 * (T.card : ℝ) + 1 ≤ (support a).card + (U.card : ℝ) := by
    exact_mod_cast hc
  have hm : ((support a).card : ℝ) + 9 - 10 * deficit a ≤ (U.card : ℝ) := by
    linarith only [hsize, hc']
  have hne : U.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (show (0 : ℝ) < U.card by linarith only [hm, hsmall]))
  exact ⟨U, d, hu, hne, hd, he, hm⟩

/-- The antichain with the constant used in the transfer argument. -/
theorem dominant (ha : ∀ x, 0 < a x) (hsmall : 12 * deficit a < (support a).card) :
    ∃ U : Finset P, ∃ d : ℕ, AC U ∧ U.Nonempty ∧ 0 < d ∧
      (∀ y ∈ U, a y = d) ∧ ((support a).card : ℝ) - 12 * deficit a ≤ (U.card : ℝ) := by
  have hp := deficit_one ha
  obtain ⟨U, d, hu, hne, hd, he, hm⟩ :=
    dominant_strong ha (by linarith only [hsmall, hp])
  exact ⟨U, d, hu, hne, hd, he, by linarith only [hm, hp]⟩

/-- All conclusions use the same antichain and the same positive step. -/
structure EqualWeights (a : P → ℕ) (U : Finset P) (d : ℕ) : Prop where
  antichain : AC U
  nonempty : U.Nonempty
  positive : 0 < d
  uniform : ∀ y ∈ U, a y = d
  large : ((support a).card : ℝ) - 12 * deficit a ≤ (U.card : ℝ)
  choices : 2 ^ U.card ≤ (ideals P).card
  progression : prog (mass a (lower U)) d (U.card + 1) ⊆ support a
  incomparable : ∀ x, a x < d → (free U x).card ≤ (support a).card - U.card - 1
  longest : 5 * (support a).card < 6 * (U.card + 1) →
    ∀ b e k, Longest (support a) b e k → d = e
  exceptional : (exceptionalIdeals a U d).card ≤
    (support a).card * 2 ^ (2 * ((support a).card - U.card))

/-- Equal weights and overlap for arbitrary finite posets. -/
theorem equal_weights_and_overlap (a : P → ℕ) (ha : ∀ x, 0 < a x)
    (hsmall : 12 * deficit a < (support a).card) :
    ∃ U : Finset P, ∃ d : ℕ, EqualWeights a U d := by
  obtain ⟨U, d, hu, hne, hd, he, hm⟩ := dominant ha hsmall
  exact ⟨U, d, hu, hne, hd, he, hm, antichain_ideal_count hu, equal_progression hu he,
    fun _ hx => lighter_incomparable ha hu he hx,
    fun hl _ _ _ hmax => longest_step hu hne hd he hl hmax, forced_count ha hu he⟩

#print axioms deficit_one
#print axioms matching_deficit
#print axioms dominant_strong
#print axioms dominant
#print axioms equal_weights_and_overlap

end WeightEqual
