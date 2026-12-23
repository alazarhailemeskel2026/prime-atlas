import WindowMomentPrices
import WindowMomentSampling
import ForcedWordRemaining

/-!
# A certified ordinary window from a concrete schedule

The schedule is built for the fixed origin and interval experiment.
The same history, sentinel draw and event are used in every field
of the resulting ForcedWord.LocalWindow. The external inputs are the
geometry and local product estimates, the monitor and incidence bounds,
the total overhead, the complementary words, and the exceptional tail.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule
variable {V Q : Type} {d k t : ℕ} (S : Schedule V Q d k)

open PilotTransfer Branch
variable {H K : Type} {X : Pilot} {b : Bool} {m x : ℕ} {T : Finset ℕ}
    {message : ℕ → X.Ω → H} {terminal : X.Ω → K}
    {f : ℕ → Fin d → Fin k → X.Ω → ℝ} {E : X.Ω → Prop}
    {B C s u : ℝ} {D cost : ℕ → ℝ} {θ : Params}

/-- All computational choices have been fixed by the schedule. The
monitor is used only after restricting to the good event. -/
theorem valid (hg : S.Geometry)
    (hk : S.Kernels X b x t T message terminal f E B D)
    (hρ : S.ρ ≤ (2 : ℝ) ^ (-99 : ℝ)) (hstar : S.main → S.i₀ < S.test ∧ S.test ∈ T)
    (hl : ∀ w ∈ X.support, ∀ y, Locked (fun l j => f j y l w) T univ)
    (hm : ∀ w ∈ X.support, E w → S.Monitored T (fun y l j => f j y l w))
    (hC : 0 ≤ C) (hc : CostBound (S.price (t := t)) C) :
    (S.plan t T message terminal f).Local (X := X) b x S.regular E T S.ρ B C D := by
  refine ⟨S.positive, hk.overhead, hC, hk.stage_cost, hk.event, S.upper_distinct hg,
    hk.lower, hk.sentinel, hk.factor_nonneg, hk.known, ?_, ?_, hk.stage, ?_, ?_, hc⟩
  · exact fun p i a j _ => S.separated hg T p i a j
  · exact fun p i a j _ => S.clean hg T p i a j
  · intro p w hw he i hr
    exact S.replacement message terminal f hρ hstar (hl w hw) (hk.lower w hw) (hm w hw he) hr
  · exact fun _ _ _ he => S.prior he

#print axioms valid

/-- The order of the moment is fixed at m². The price, masks and
retained factors in this witness are all defined by Schedule.plan. -/
def localWindow (hg : S.Geometry)
    (hk : S.Kernels X b x (m ^ 2) T message terminal f E B D)
    (hρ : S.ρ ≤ (2 : ℝ) ^ (-99 : ℝ)) (hstar : S.main → S.i₀ < S.test ∧ S.test ∈ T)
    (hl : ∀ w ∈ X.support, ∀ y, Locked (fun l j => f j y l w) T univ)
    (hm : ∀ w ∈ X.support, E w → S.Monitored T (fun y l j => f j y l w))
    (hC : 0 < C) (hc : CostBound (S.price (t := m ^ 2)) C)
    (hs : B ≤ Real.exp s) (hcost : ∀ j ∈ T, D j ≤ Real.exp (cost j))
    (htotal : s + ∑ j ∈ T, cost j ≤ ((m ^ 2 : ℕ) : ℝ) * Real.log 2)
    (hlevel : 1 + 4 * C ≤ θ.c1)
    (hrest : ∀ w ∈ X.support, E w →
      average (selected X b d k x (fun i => ¬ S.regular i)) w ≤ 1)
    (htail : (pilotLaw X).prob (fun w => ¬ E w) ≤ u) :
    ForcedWord.LocalWindow θ X b m x d k u where
  J := ℕ
  Branch := Bool
  H := H
  K := K
  V := V
  Q := Q
  plan := S.plan (m ^ 2) T message terminal f
  R := S.regular
  E := E
  stages := T
  ρ := S.ρ
  B := B
  C := C
  D := D
  s := s
  cost := cost
  valid := S.valid hg hk hρ hstar hl hm hC.le hc
  sentinel_cost := hs
  stage_cost := hcost
  total_cost := htotal
  positive := hC
  level := hlevel
  rest := hrest
  tail := htail

#print axioms localWindow

end Schedule
end WindowMoment
