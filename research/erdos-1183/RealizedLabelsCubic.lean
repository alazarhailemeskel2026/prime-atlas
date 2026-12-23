import RealizedLabels
import CubicLabelWords

/-!
# Prefix coordinates for the finite experiment

Stage zero reads only the slow coordinates. Later stages append the
successive cubic pairs, including every intermediate stage. Group the
positions with the same prefix into one finite class. This representation
has a fixed finite codomain at all stages and a literal first projection
to the slow alphabet. Equality can be checked directly slot by slot on
the original positions, with no upper bound on the terminal stage.
-/

set_option autoImplicit false

open Finset Erdos1183.CubicLabel
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {β : Type} {N x y : ℕ}

abbrev StageSites (N : ℕ) (f : ℕ → β) :=
  Sites N f × Set (Sites N (id : ℕ → ℕ))

def slots (Q P : ℕ → ℕ) (i x : ℕ) (j : ↥(Icc 1 i)) :=
  pair (Q j.val) (P j.val) x

def stage (N : ℕ) (f : ℕ → β) (Q P : ℕ → ℕ) (i x : ℕ) : StageSites N f :=
  (site N f x, fiber id (slots Q P i) (site N id x))

theorem stage_slow (N : ℕ) (f : ℕ → β) (Q P : ℕ → ℕ) (i x : ℕ) :
    (stage N f Q P i x).1 = site N f x := rfl

theorem slots_eq (Q P : ℕ → ℕ) (i x y : ℕ) :
    slots Q P i x = slots Q P i y ↔
      ∀ j ∈ Icc 1 i, pair (Q j) (P j) x = pair (Q j) (P j) y := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j, hj⟩
  · intro h
    funext j
    exact h j.val j.property

theorem stage_eq (f : ℕ → β) (Q P : ℕ → ℕ) (i : ℕ) (hx : x < N) (hy : y < N) :
    stage N f Q P i x = stage N f Q P i y ↔
      site N f x = site N f y ∧
      ∀ j ∈ Icc 1 i, pair (Q j) (P j) x = pair (Q j) (P j) y := by
  have hp : Projects id (slots Q P i) := by
    intro a b hab
    exact congrArg (slots Q P i) (show a = b from hab)
  rw [stage, stage, Prod.mk.injEq, hp.fiber_site hx hy, slots_eq]

theorem stage_eq_raw (f : ℕ → β) (Q P : ℕ → ℕ) (i : ℕ) (hx : x < N) (hy : y < N) :
    stage N f Q P i x = stage N f Q P i y ↔ f x = f y ∧
      ∀ j ∈ Icc 1 i, pair (Q j) (P j) x = pair (Q j) (P j) y := by
  rw [stage_eq f Q P i hx hy, site_eq f hx hy]

theorem stage_zero (f : ℕ → β) (Q P : ℕ → ℕ) (hx : x < N) (hy : y < N) :
    stage N f Q P 0 x = stage N f Q P 0 y ↔ site N f x = site N f y := by
  rw [stage_eq f Q P 0 hx hy]
  simp

#print axioms slots_eq
#print axioms stage_eq
#print axioms stage_eq_raw
#print axioms stage_zero

end RealizedLabels
