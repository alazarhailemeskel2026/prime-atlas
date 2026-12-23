import LabelPrefixKeys
import RealizedLabelsCubic

/-!
# The finite site realization

Restrict a semantic slow key to the finite interval, and attach each
cubic stage by its equality class on that interval. This constructs
the Keys interface even when the experiment contains no positions.
-/

set_option autoImplicit false
open Finset Erdos1183.CubicLabel RealizedLabels
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {β : Type} (N : ℕ) (f : ℕ → β) (Q : ℕ → ℕ) (hv : ∀ j, Valid (Q j))

def realized : Keys (Sites N f) (StageSites N f) N where
  Q := Q
  valid := hv
  slow := site N f
  site := stage N f Q (fun j => mesh (Q j))
  forget := Prod.fst
  drop := stage_slow N f Q (fun j => mesh (Q j))
  same := fun i _ _ hx hy => stage_eq f Q (fun j => mesh (Q j)) i hx hy

theorem realized_slow (x : ℕ) :
    (realized N f Q hv).slow x = site N f x := rfl

theorem realized_site (i x : ℕ) :
    (realized N f Q hv).site i x = stage N f Q (fun j => mesh (Q j)) i x := rfl

theorem realized_lower {i j x : ℕ} (hj : j ≤ i) (hx : x < N) :
    (realized N f Q hv).lower j i (stage N f Q (fun j => mesh (Q j)) i x) =
      stage N f Q (fun j => mesh (Q j)) j x :=
  (realized N f Q hv).lower_read hj hx

#print axioms realized
#print axioms realized_lower
end LabelPrefix
