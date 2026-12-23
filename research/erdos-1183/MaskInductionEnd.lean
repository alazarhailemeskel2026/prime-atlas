import MaskInductionEstimates
import SumsetModerateExposure

/-!
# Transfer from the local removal and progression estimates

The sparse sampling theorem supplies the separated-shifts threshold
and constant. All remaining assumptions are in Previous and concern
the earlier conditional estimates on a finite pilot box.
-/

set_option autoImplicit false
open PilotTransfer
noncomputable section

namespace MaskInduction

theorem in_transfer {ε α : ℝ} {θ : Params} (h : Previous ε α θ) :
    PilotTransfer.TransferAt ε α θ :=
  h.transfer (SumsetModerate.mask_exposed θ)

theorem all_transfer (h : ∃ ε₀ α₀ : ℝ, 0 < ε₀ ∧ ∀ ε α : ℝ, 0 < ε → ε < ε₀ →
    α₀ < α → ∀ θ : Params, Previous ε α θ) : PilotTransfer.Transfer := by
  obtain ⟨ε₀,α₀,hε,h⟩ := h
  exact ⟨ε₀,α₀,hε,fun ε α he he' ha θ => in_transfer (h ε α he he' ha θ)⟩

#print axioms in_transfer
#print axioms all_transfer
end MaskInduction
