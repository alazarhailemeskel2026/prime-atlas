import RealizedLabelsSupply
import MatrixLabelSelection

/-!
# The matrix draw and the pilot interface

The rank, atom and pair estimates now use the same finite frequency
sample for every window. With this selection made, an assembly of
the deterministic stage tests suffices for both pilot estimates.
-/

set_option autoImplicit false
noncomputable section

namespace RealizedLabels

variable {ε A : ℝ} {D : Dimensions ε}

theorem frequencies (D : Dimensions ε) : Frequencies D := by
  intro G
  exact MatrixLabel.matrix_selection.{0,0} (σ:=Fin D.s) G (Fintype.card_fin D.s)
    D.c_small (fun _ h => D.matrix_plan h)

theorem Assembly.pilot (h : Assembly D A) (hA : 1 ≤ A) : ForcedWord.Supply ε A :=
  h.supply hA (frequencies D)

theorem pilot_experiments
    (h : ∀ ε A : ℝ, 0 < ε → ε < 1 → 100 < A → ∀ D : Dimensions ε, Assembly D A) :
    PilotTransfer.Experiments := by
  apply experiments
  intro ε A he he' hA D
  exact (h ε A he he' hA D).construction (by linarith only [hA]) (frequencies D)

#print axioms frequencies
#print axioms Assembly.pilot
#print axioms pilot_experiments

end RealizedLabels
