import MaskInductionSchedule

/-!
# Fixing longest progressions before the band descent

For any enumeration of central and terminal products, choose one
longest progression in the support of each actual persistent factor.
The choice depends only on its identifier. Values outside the finite
set of identifiers are immaterial, including for an empty enumeration.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction.Band

variable {H : Candidate} {d : ℕ} {B : Cells H d} {S : Finset ℕ}

theorem factors (R : Selection B S) :
    ∃ p : ℕ → MaskInduction.Factor, ∀ i ∈ S, (p i).H = persistent H (R.cell i).H := by
  let one : Candidate := {
    carrier := Fin 1
    weight := fun _ => 1
    positive := fun _ => Nat.zero_lt_one
    shift := 0 }
  obtain ⟨q,_⟩ := factor_exists one ⟨⟨0,Nat.zero_lt_one⟩⟩
  let p := fun i => if hi : i ∈ S then (R.has_factor hi).choose else q
  refine ⟨p,fun i hi => ?_⟩
  rw [show p i = (R.has_factor hi).choose from dif_pos hi]
  exact (R.has_factor hi).choose_spec

#print axioms factors
end MaskInduction.Band
