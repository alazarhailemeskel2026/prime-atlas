import WindowMomentPilot
import WindowMomentSentinel
import WindowMomentBranches
import WindowMomentBudget

/-!
# A finite reduction for the short window moment

This module joins the position, word, ordered-list and pilot interfaces.
The lists have t independent starts with replacement. An instance of
Plan fixes the labels, the signing factors, the choice of words to keep
before the sentinel draw, and each branch's retained positions and cost.
These selections depend on the list of starts and never on the outcomes.

The input estimates in Plan.Local concern the sentinel and stage laws
only on sets with distinct labels, the within-word replacement on the
good event, and the scalar budget for one fresh start. The other inputs
are label bookkeeping, the bounds on the factors, and observability of
earlier draws. The modules on branches, collision marks, sampling kernels
and incidence bounds give sufficient conditions for these inputs.

The conclusion concerns the window in one finite experiment. Numerical
incidence estimates, construction of the sampling laws, the probability
of the exceptional event and the treatment of nonregular or remote words
are separate inputs. No existence of a pilot distribution is asserted.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

open PilotTransfer

/-- Label and factor data at all potential occurrences in a window.
The scalar includes all costs, including sentinel erasures. -/
structure Plan (Ω J A H K V Q : Type) (d k t : ℕ) where
  message : J → Ω → H
  terminal : Ω → K
  upper : Fin d → Fin k → V
  label : J → Fin d → Fin k → Q
  factor : J → Fin d → Fin k → Ω → ℝ
  keep : Draw t (Fin d) → Fin t → Prop
  retain : Draw t (Fin d) → Fin t → A → J → Finset (Fin k)
  scalar : Draw t (Fin d) → Fin t → A → ℝ
  nonneg : ∀ p i a, 0 ≤ scalar p i a

namespace Plan
variable {Ω J A H K V Q : Type} {d k t m : ℕ}

/-- Expanding a word over its branches uses the same base factors
on all overlapping positions. -/
def terms (W : Plan Ω J A H K V Q d k t) (p : Draw t (Fin d)) : Terms Ω J A t where
  cost := W.scalar p
  factor i a j w := ∏ l ∈ W.retain p i a j, W.factor j (p i) l w
  cost_nonneg := W.nonneg p

/-- The projected mean of a doubled one-site variable is expressed as
the product of its stage factors. The identity can be obtained by
locked_product when only the locking stage is nonunit. -/
def mean (W : Plan Ω J A H K V Q d k t) (T : Finset J) (i : Fin d)
    (l : Fin k) (w : Ω) : ℝ := ∏ j ∈ T, W.factor j i l w

def word (W : Plan Ω J A H K V Q d k t) (T : Finset J) (ρ : ℝ)
    (p : Draw t (Fin d)) : Fin t → Ω → ℝ :=
  Sentinel.projected (fun i => W.upper (p i)) (W.keep p) ρ
    (fun z => W.mean T (p z.1) z.2)

/-- Every start outside R has zero projected contribution. -/
def data (W : Plan Ω J A H K V Q d k t) (T : Finset J) (ρ : ℝ)
    (R : Fin d → Prop) : Data Ω (Fin d) J H K A t where
  terms := W.terms
  message := W.message
  terminal := W.terminal
  projected p i w := W.word T ρ p i w * ind R (p i)

variable [Fintype A] [LinearOrder J] {X : Pilot} {b : Bool} {x : ℤ} {θ : Params} {N : ℕ}
  {ρ B C : ℝ} {T : Finset J} {D : J → ℝ} {E : X.Ω → Prop} {R : Fin d → Prop}

/-- Local hypotheses on a planned list expansion. Distinctness tests
are against the original full words, even for discarded occurrences.
The two sampling estimates are inequalities of sums on individual
history fibers. Only replacement uses the good event as a condition. -/
structure Local (W : Plan X.Ω J A H K V Q d k t)
    (b : Bool) (x : ℤ) (R : Fin d → Prop) (E : X.Ω → Prop)
    (T : Finset J) (ρ B C : ℝ) (D : J → ℝ) : Prop where
  positive : 0 < ρ
  overhead : 0 ≤ B
  budget : 0 ≤ C
  stage_cost : ∀ j ∈ T, 0 ≤ D j
  event : (pilotLaw X).Observed W.terminal (ind E)
  upper_distinct : ∀ p i, W.keep p i → Function.Injective (W.upper (p i))
  lower : ∀ w ∈ X.support, ∀ i l, 2 * ρ ≤ W.mean T i l w
  sentinel : ∀ p : Draw t (Fin d), Sentinel.DistinctLaw (pilotLaw X) W.terminal
    (fun i => W.upper (p i)) (fun z => site X b d k x (p z.1) z.2)
    (fun z => W.mean T (p z.1) z.2) B
  factor_nonneg : ∀ j ∈ T, ∀ i l, ∀ w ∈ X.support, 0 ≤ W.factor j i l w
  known : ∀ j ∈ T, ∀ r ∈ T, r < j → ∀ i l,
    (pilotLaw X).Observed (W.message j) (W.factor r i l)
  separated : ∀ (p : Draw t (Fin d)) i a j, j ∈ T →
    Set.InjOn (W.label j (p i)) (W.retain p i a j)
  clean : ∀ p i a j, j ∈ T → ∀ l ∈ W.retain p i a j,
    l ∉ marks (fun r => W.label j (p r)) i
  stage : ∀ (p : Draw t (Fin d)) j, j ∈ T → ∀ U : Finset (Fin t × Fin k),
    U.card ≤ t * k → Set.InjOn (fun z : Fin t × Fin k => W.label j (p z.1) z.2) U →
    (pilotLaw X).GivenLE (W.message j)
      (fun w => ∏ z ∈ U, W.factor j (p z.1) z.2 w) (fun _ => D j)
  replacement : ∀ p : Draw t (Fin d), ∀ w ∈ X.support, E w → ∀ i, R (p i) →
    W.word T ρ p i w ≤ (W.terms p).value T i w
  prior : ∀ (p q : Draw t (Fin d)) i, (∀ r, r ≤ i → p r = q r) → W.scalar p i = W.scalar q i
  cost : CostBound (fun p => (W.terms p).price) C

variable {W : Plan X.Ω J A H K V Q d k t}

/-- No conditional estimate for overlapping labels is needed. -/
theorem Local.stages (h : W.Local (X := X) b x R E T ρ B C D) (p : Draw t (Fin d)) :
    (W.terms p).Valid (pilotLaw X) T W.message D := by
  refine Terms.valid_of_sites (fun j i => W.label j (p i))
    (fun j z => W.factor j (p z.1) z.2) (W.retain p) h.stage_cost
    (fun _ _ _ _ => rfl) (fun j hj z => h.factor_nonneg j hj (p z.1) z.2)
    (fun j hj r hr hrj z => h.known j hj r hr hrj (p z.1) z.2)
    (h.separated p) (h.clean p) ?_
  intro j hj U hu
  rw [Fintype.card_fin] at hu
  exact h.stage p j hj U hu

/-- Verify all inputs to the general finite moment theorem. -/
theorem Local.valid (h : W.Local (X := X) b x R E T ρ B C D)
    (hX : TwoValuedOn θ N X) (hx : 0 ≤ x)
    (hfit : x + (windowSpan d k : ℤ) ≤ N) :
    (W.data T ρ R).Valid (pilotLaw X) (selected X b d k x R) E T D B C := by
  refine ⟨h.overhead, h.budget, h.event, h.stages, ?_, ?_, ?_, h.cost⟩
  · intro p
    exact (h.sentinel p).erase (W.keep p) (fun i => ind R (p i))
      h.overhead h.positive (fun _ => ind_nonneg R _) (h.upper_distinct p)
      (fun _ hw z => site_bounds hX hx hfit (p z.1) z.2 hw)
      (fun w hw z => h.lower w hw (p z.1) z.2)
  · intro p w hw he i
    change 0 ≤ W.word T ρ p i w * ind R (p i) ∧
      W.word T ρ p i w * ind R (p i) ≤ (W.terms p).value T i w
    by_cases hr : R (p i)
    · simp only [ind, if_pos hr, mul_one]
      refine ⟨?_, h.replacement p w hw he i hr⟩
      unfold word Sentinel.projected
      split
      · have hp := h.positive
        refine mul_nonneg (by positivity) (prod_nonneg fun l _ => ?_)
        exact le_trans (by positivity) (h.lower w hw (p i) l)
      · positivity
    · simp only [ind, if_neg hr, mul_zero, le_refl, true_and]
      exact (h.stages p).value_nonneg i hw
  · apply prefix_of_agree
    intro p q i he
    change (∑ a, W.scalar p i a) = ∑ a, W.scalar q i a
    rw [h.prior p q i he]

/-- The moment before absorbing the losses, in the pilot's own
finite probability space. -/
theorem Local.moment (h : W.Local (X := X) b x R E T ρ B C D) (hd : 0 < d)
    (hX : TwoValuedOn θ N X) (hx : 0 ≤ x)
    (hfit : x + (windowSpan d k : ℤ) ≤ N) :
    (pilotLaw X).expect (fun w => ind E w * average (selected X b d k x R) w ^ t) ≤
      B * (∏ j ∈ T, D j) * C ^ t := by
  letI : NeZero d := ⟨hd.ne'⟩
  exact (h.valid hX hx hfit).moment

/-- With logarithmic losses at most m² log 2, a positive scalar budget
C and c₁ at least 1 + 4C give the stated window rate. The restriction to
the ordinary part can alternatively be made via Data.Valid.window_tail. -/
theorem window_rate {W : Plan X.Ω J A H K V Q d k (m ^ 2)}
    (h : W.Local (X := X) b x R E T ρ B C D)
    (hd : 0 < d) (hX : TwoValuedOn θ N X) (hx : 0 ≤ x)
    (hfit : x + (windowSpan d k : ℤ) ≤ N)
    {s : ℝ} {u : J → ℝ} (hs : B ≤ Real.exp s)
    (hu : ∀ j ∈ T, D j ≤ Real.exp (u j))
    (hcost : s + ∑ j ∈ T, u j ≤ ((m ^ 2 : ℕ) : ℝ) * Real.log 2)
    (hC : 0 < C) (hc : 1 + 4 * C ≤ θ.c1)
    (hrest : ∀ w ∈ X.support, E w →
      average (selected X b d k x (fun i => ¬R i)) w ≤ 1) :
    X.prob (windowFailure θ b d k x) ≤
      ((2 : ℝ) ^ (m ^ 2))⁻¹ + (pilotLaw X).prob (fun w => ¬E w) := by
  exact (h.valid hX hx hfit).window_failure hd hX hx hfit
    (show 0 < 2 * C by positivity)
    (WindowMoment.overhead h.overhead h.budget h.stage_cost hs hu hcost)
    (by linarith) hrest

#print axioms Local.stages
#print axioms Local.valid
#print axioms Local.moment
#print axioms window_rate

end Plan
end WindowMoment
