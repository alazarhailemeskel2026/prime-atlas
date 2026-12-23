import ForcedWordLimits
import WindowMoment

/-!
# The remaining short-window interface

Each ordinary contained window may use a different moment expansion.
Its history, stage, branch, upper-label and stage-label types need not
be fixed across interval lengths or origins. The uniform quantities
are the bounds on the stage exception, the limiting density of
exceptional origins and their combined cost. Apply the finite moment
estimate at each individual window and only then average over origins.
-/

set_option autoImplicit false
open Finset PilotTransfer WindowMoment
open scoped Classical
noncomputable section

namespace ForcedWord

variable {N m x d k : ℕ} {b : Bool} {θ : Params} {c : Config} {u ε A : ℝ}

/-- All local data for a single window, including its exceptional event.
The stage and branch types are fields of this particular witness. -/
structure LocalWindow (θ : Params) (X : Pilot) (b : Bool) (m x d k : ℕ) (u : ℝ) where
  J : Type
  [order : LinearOrder J]
  Branch : Type
  [finite : Fintype Branch]
  H : Type
  K : Type
  V : Type
  Q : Type
  plan : WindowMoment.Plan X.Ω J Branch H K V Q d k (m^2)
  R : Fin d → Prop
  E : X.Ω → Prop
  stages : Finset J
  ρ : ℝ
  B : ℝ
  C : ℝ
  D : J → ℝ
  s : ℝ
  cost : J → ℝ
  valid : plan.Local (X := X) b x R E stages ρ B C D
  sentinel_cost : B ≤ Real.exp s
  stage_cost : ∀ j ∈ stages, D j ≤ Real.exp (cost j)
  total_cost : s + ∑ j ∈ stages, cost j ≤ ((m ^ 2 : ℕ) : ℝ) * Real.log 2
  positive : 0 < C
  level : 1 + 4 * C ≤ θ.c1
  rest : ∀ w ∈ X.support, E w →
    average (selected X b d k x (fun i => ¬R i)) w ≤ 1
  tail : (pilotLaw X).prob (fun w => ¬E w) ≤ u

attribute [instance] LocalWindow.order LocalWindow.finite

theorem LocalWindow.bound {X : Pilot} (W : LocalWindow θ X b m x d k u)
    (hd : 0 < d) (hX : TwoValuedOn θ N X) (hf : x + windowSpan d k ≤ N) :
    X.prob (windowFailure θ b d k x) ≤ ((2:ℝ) ^ (m^2))⁻¹ + u := by
  have hf' : (x:ℤ) + (windowSpan d k : ℤ) ≤ N := by exact_mod_cast hf
  exact (WindowMoment.Plan.window_rate W.valid hd hX (Int.natCast_nonneg x) hf'
    W.sentinel_cost W.stage_cost W.total_cost W.positive W.level W.rest).trans
      (add_le_add le_rfl W.tail)

/-- Uniform inputs for a fixed target, scale, step and length. Only
the average density of remote starts enters the limiting bound. -/
structure WindowInputs (θ : Params) (X : ℕ → Pilot) (b : Bool) (m d k : ℕ) where
  remote : ℕ → Finset ℕ
  r : ℝ
  u : ℝ
  nonneg : 0 ≤ u
  density : UpperLimit (fun N => ((remote N).card:ℝ) / N) r
  budget : ∀ a : ℕ, 0 < a →
    (d:ℝ)^a * (((2:ℝ) ^ (m^2))⁻¹ + u + r) ≤ θ.windowConst a
  windows : ∀ N, ∀ x ∈ range N, x + windowSpan d k ≤ N → x ∉ remote N →
    Nonempty (LocalWindow θ (X N) b m x d k u)

variable {X : ℕ → Pilot}

theorem WindowInputs.limit (W : WindowInputs θ X b m d k)
    (hd : 0 < d) (hX : ∀ N, TwoValuedOn θ N (X N)) (a : ℕ) (ha : 0 < a) :
    UpperLimit (fun N => (d:ℝ)^a *
      startMean (X N) N (windowSpan d k) (windowFailure θ b d k)) (θ.windowConst a) := by
  refine start_mean_limit W.remote (add_nonneg (by positivity) W.nonneg)
    (by positivity) W.density (W.budget a ha) ?_
  intro N x hx hf hgood
  obtain ⟨L⟩ := W.windows N x hx hf hgood
  exact L.bound hd (hX N) hf

theorem Remaining.of_windows (hX : ∀ N, TwoValuedOn θ N (X N))
    (h : ∀ b m d k, c.start ≤ m → AtScale m d → 3 ≤ k →
      k < 2*c.t m → Nonempty (WindowInputs θ X b m d k)) :
    Remaining c θ X := by
  intro b m d k hm hd hk ht
  obtain ⟨W⟩ := h b m d k hm hd hk ht
  exact W.limit hd.step_pos hX

theorem finish_windows (hc : Cutoffs c ε θ) (hr : WindowRoom c ε θ)
    (hf : ∀ N, FiniteBounds c ε A θ N (X N))
    (h : ∀ b m d k, c.start ≤ m → AtScale m d → 3 ≤ k →
      k < 2*c.t m → Nonempty (WindowInputs θ X b m d k)) :
    ExperimentBounds ε A θ X :=
  finish hc hr hf (Remaining.of_windows (fun N => (hf N).values) h)

#print axioms LocalWindow.bound
#print axioms WindowInputs.limit
#print axioms Remaining.of_windows
#print axioms finish_windows

end ForcedWord
