import MatrixLabelWindow
import MatrixProbReady

/-!
# Interface for the simultaneous matrix draw

All conclusions use a single finite frequency array. The constants,
schedule and threshold are independent of its horizon. The rank estimates
and the prescribed-vector atom bounds refer to the same band, with the
latter also holding on every subset of the supplied exponent set.
-/

set_option autoImplicit false

universe u v
namespace MatrixLabel
open Finset
open scoped Classical
noncomputable section

variable {σ : Type u} [Fintype σ] {s L N : ℕ} {c : ℝ}

structure Selected (G : Schedule s c) (ρ : ℝ) (hL : 0 < L)
    (ω : Fin L → MatrixProb.Draw σ (Fin N)) (m : ℕ) (C K : ℝ) : Prop where
  ready : MatrixProb.Ready G ρ C m
  outside : ω ∉ MatrixProb.exceptional (MatrixProb.scheduled G) Fin.val
    (MatrixProb.band hL ρ m) m
  atoms : ∃ H : Finset ℕ,
    (∀ i ∈ MatrixProb.band hL ρ m, i.val ∈ H) ∧ AtomControl G hL ω m H C
  pair : PairControl.{u,v} G hL ω m K
  single : SingleControl.{u,v} G hL ω m K

def Supplied (G : Schedule s c) (σ : Type u) [Fintype σ] (ρ : ℝ)
    (start : ℕ) (C K : ℝ) : Prop :=
  ∀ {L N : ℕ} (hL : 0 < L), 2^L*L^2 ≤ N →
    ∃ ω : Fin L → MatrixProb.Draw σ (Fin N),
      ∀ m ≥ start, m < L → Selected.{u,v} G ρ hL ω m C K

end
end MatrixLabel
