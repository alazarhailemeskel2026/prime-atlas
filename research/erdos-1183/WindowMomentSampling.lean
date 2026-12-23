import WindowMomentSchedule
import WindowMoment

/-!
# The sampling fields of a window schedule

This interface isolates the stage and sentinel estimates from all
deterministic selections, charges and local gain comparisons. The
conditional estimates apply to arbitrary sets with distinct potential
labels. They do not depend on which branches the schedule selects.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule
variable {V Q : Type} {d k t : ℕ} (S : Schedule V Q d k)

open PilotTransfer

/-- Sampling information for the order t moment in one finite window.
The site factor f ranges over the original d by k rectangle, including
words that will be dropped. -/
structure Kernels {H K : Type} (X : Pilot) (b : Bool) (x t : ℕ)
    (T : Finset ℕ) (message : ℕ → X.Ω → H) (terminal : X.Ω → K)
    (f : ℕ → Fin d → Fin k → X.Ω → ℝ) (E : X.Ω → Prop)
    (B : ℝ) (D : ℕ → ℝ) : Prop where
  overhead : 0 ≤ B
  stage_cost : ∀ j ∈ T, 0 ≤ D j
  event : (pilotLaw X).Observed terminal (ind E)
  lower : ∀ w ∈ X.support, ∀ i l, 2 * S.ρ ≤ ∏ j ∈ T, f j i l w
  sentinel : ∀ p : Draw t (Fin d), Sentinel.DistinctLaw (pilotLaw X) terminal
    (fun i => S.upper (p i)) (fun z => site X b d k x (p z.1) z.2)
    (fun z w => ∏ j ∈ T, f j (p z.1) z.2 w) B
  factor_nonneg : ∀ j ∈ T, ∀ i l, ∀ w ∈ X.support, 0 ≤ f j i l w
  known : ∀ j ∈ T, ∀ r ∈ T, r < j → ∀ i l,
    (pilotLaw X).Observed (message j) (f r i l)
  stage : ∀ (p : Draw t (Fin d)) j, j ∈ T → ∀ U : Finset (Fin t × Fin k),
    U.card ≤ t * k → Set.InjOn (fun z : Fin t × Fin k => S.label j (p z.1) z.2) U →
    (pilotLaw X).GivenLE (message j)
      (fun w => ∏ z ∈ U, f j (p z.1) z.2 w) (fun _ => D j)

end Schedule
end WindowMoment
