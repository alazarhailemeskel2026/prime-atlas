import WindowMomentExpansion
import WindowMomentStarts

/-!
# The window moment and its tail bound

For every ordered list of starts, a sentinel projection and the
pointwise replacement inequalities are inputs. The corresponding
stage products have one-step bounds conditional on their pasts.
The scalar cost of the current word has bounded average at fixed
earlier starts. None of these hypotheses is a bound for the window
moment.

We expand the moment over lists with replacement. Within each list,
all choices of retained factors are expanded before integrating the
stages in reverse order. A second reverse summation eliminates the
starts. The good-event indicator may depend on all stage draws.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

variable {S Ω J H A K : Type} {t : ℕ} [Fintype S]

/-- Mean over every position of the window, including zero terms. -/
def average (F : S → Ω → ℝ) (w : Ω) : ℝ :=
  (∑ x, F x w) / Fintype.card S

/-- The assignment p includes an independent start for every factor
in the power, with the full start cardinality as denominator. -/
theorem expand_moment (μ : Law Ω) (E : Ω → Prop) (F : S → Ω → ℝ) (t : ℕ) :
    μ.expect (fun w => ind E w * average F w ^ t) =
      ((Fintype.card S : ℝ) ^ t)⁻¹ *
        ∑ p : Draw t S, μ.expect (fun w => ind E w * ∏ i, F (p i) w) := by
  have he : (fun w => ind E w * average F w ^ t) =
      (fun w => ((Fintype.card S : ℝ) ^ t)⁻¹ *
        ∑ p : Draw t S, ind E w * ∏ i, F (p i) w) := by
    funext w
    unfold average
    rw [div_pow, power_sum t (fun x => F x w), ← mul_sum, div_eq_mul_inv]
    ring
  rw [he, Law.scale, Law.sum_expect]

variable [LinearOrder J] [Fintype A] {μ : Law Ω} {F : S → Ω → ℝ}
  {E : Ω → Prop} {C B : ℝ} {stages : Finset J} {D : J → ℝ}

/-- Input data for a whole moment. Both the list of stages and the
list of alternative terms may be padded, respectively by unit factors
and by branches with zero scalar cost. -/
structure Data (Ω S J H K A : Type) (t : ℕ) where
  terms : Draw t S → Terms Ω J A t
  message : J → Ω → H
  terminal : Ω → K
  projected : Draw t S → Fin t → Ω → ℝ

namespace Data

variable {X : Data Ω S J H K A t}

/-- The product on the left of the projection may include repeated
occurrences of the same start. The terms and prices only use labels.
The factors in the terms, and the projected values, may be random. -/
structure Valid (X : Data Ω S J H K A t) (μ : Law Ω) (F : S → Ω → ℝ)
    (E : Ω → Prop) (stages : Finset J) (D : J → ℝ) (B C : ℝ) : Prop where
  overhead : 0 ≤ B
  budget : 0 ≤ C
  event : μ.Observed X.terminal (ind E)
  conditional : ∀ p, (X.terms p).Valid μ stages X.message D
  sentinel : ∀ p, μ.GivenLE X.terminal (fun w => ∏ i, F (p i) w)
    (fun w => B * ∏ i, X.projected p i w)
  replacement : ∀ p, ∀ w ∈ μ.support, E w → ∀ i,
    0 ≤ X.projected p i w ∧ X.projected p i w ≤ (X.terms p).value stages i w
  prior : PrefixCost (fun p => (X.terms p).price)
  cost : CostBound (fun p => (X.terms p).price) C

/-- The raw moment bound before absorbing the two overheads. -/
theorem Valid.moment [Nonempty S]
    (hv : X.Valid μ F E stages D B C) :
    μ.expect (fun w => ind E w * average F w ^ t) ≤ B * (∏ j ∈ stages, D j) * C ^ t := by
  have hn : 0 ≤ B * ∏ j ∈ stages, D j :=
    mul_nonneg hv.overhead <| prod_nonneg
      (hv.conditional (fun _ => Classical.arbitrary S)).bound_nonneg
  have hp : 0 < (Fintype.card S : ℝ)^t := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  rw [expand_moment, inv_mul_le_iff₀ hp]
  calc
    _ ≤ ∑ p : Draw t S, B * (∏ j ∈ stages, D j) * ∏ i, (X.terms p).price i :=
      sum_le_sum fun p _ => (hv.conditional p).good_product hv.overhead hv.event
        (hv.sentinel p) (hv.replacement p)
    _ ≤ B * (∏ j ∈ stages, D j) * ((Fintype.card S : ℝ) ^ t * C ^ t) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (cost_total hv.prior hv.cost (fun p => (X.terms p).price_nonneg) hv.budget) hn
    _ = _ := by ring

end Data

namespace Law

/-- One-sided Markov estimate with an exceptional set. The failure
event need only imply the numerical violation on good outcomes. -/
theorem markov_good {Z : Ω → ℝ} {bad : Ω → Prop} {a R : ℝ}
    (ha : 0 < a)
    (hn : ∀ w ∈ μ.support, E w → 0 ≤ Z w)
    (hbad : ∀ w ∈ μ.support, E w → bad w → a ≤ Z w)
    (hm : μ.expect (fun w => ind E w * Z w ^ t) ≤ R * a ^ t) :
    μ.prob bad ≤ R + μ.prob (fun w => ¬E w) := by
  have hp := pow_pos ha t
  have aux : μ.prob bad ≤
      μ.expect (fun w => (a ^ t)⁻¹ * (ind E w * Z w ^ t) + ind (fun v => ¬E v) w) := by
    apply Law.mono
    intro w hw
    by_cases hE : E w
    · simp only [ind, if_pos hE, if_neg (not_not.mpr hE), one_mul, add_zero]
      by_cases hb : bad w
      · rw [if_pos hb, inv_mul_eq_div, one_le_div hp]
        exact pow_le_pow_left₀ ha.le (hbad w hw hE hb) t
      · rw [if_neg hb]
        exact mul_nonneg (inv_nonneg.mpr hp.le) (pow_nonneg (hn w hw hE) t)
    · simp only [ind, if_neg hE, if_pos hE, zero_mul, mul_zero, zero_add]
      split <;> norm_num
  rw [Law.add, Law.scale] at aux
  refine aux.trans (add_le_add ?_ le_rfl)
  rw [inv_mul_le_iff₀ hp, mul_comm (a ^ t)]
  exact hm

end Law

/-- If the product of all overheads times C^t is at most L^t,
the upper tail above 2L costs at most 2^(-t) plus the exceptional
probability. This form also allows other contributions to the window
that have been separately bounded on the same good event. -/
theorem Data.Valid.exceptional [Nonempty S] {X : Data Ω S J H K A t}
    (hv : X.Valid μ F E stages D B C) {L : ℝ} {bad : Ω → Prop} (hL : 0 < L)
    (hsmall : B * (∏ j ∈ stages, D j) * C ^ t ≤ L ^ t)
    (hn : ∀ w ∈ μ.support, E w → 0 ≤ average F w)
    (hbad : ∀ w ∈ μ.support, E w → bad w → 2 * L ≤ average F w) :
    μ.prob bad ≤ ((2 : ℝ) ^ t)⁻¹ + μ.prob (fun w => ¬E w) := by
  refine Law.markov_good (t := t) (mul_pos (by norm_num) hL) hn hbad ?_
  refine (hv.moment.trans hsmall).trans_eq ?_
  rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

#print axioms expand_moment
#print axioms Data.Valid.moment
#print axioms Law.markov_good
#print axioms Data.Valid.exceptional

end WindowMoment
