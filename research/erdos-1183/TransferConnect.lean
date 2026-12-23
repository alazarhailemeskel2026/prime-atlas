import TransferConnectSuccess
import TransferConnectPrevious
import SumsetModerate
import CarrierCountPair
import PilotTransfer

/-!
# The finite transfer theorem

The transfer gives a uniform bound on the expected largest weighted
ideal lattice from the two finite tests. The last consequences also
require a construction of pilots. One experimental family at a fixed
admissible pair of parameters suffices, since the transfer holds for
all pilot parameters, including enlarged test constants.
-/

set_option autoImplicit false
open PilotTransfer Filter
noncomputable section
namespace TransferConnect

theorem epsilonCut_value : epsilonCut = 1 / (16 * 10^14) := by
  norm_num [epsilonCut,localConstant,widthExponent]

theorem exponentCut_value : exponentCut = 8 * 10^15 := by
  norm_num [exponentCut,localConstant,widthExponent]

theorem scales_exist (θ : Params) : ∃ j, Scales θ localConstant j := by
  have hc : 0 < localConstant := by norm_num [localConstant,widthExponent]
  have hc' : localConstant ≤ 1/2 := by norm_num [localConstant,widthExponent]
  have he := CarrierCount.eventually_maskScale_all θ hc hc'
  obtain ⟨j,hj,hk⟩ := (he.and CarrierCount.eventually_pairConcentration).exists
  exact ⟨j,hj,hk⟩

theorem pair_bounds : PairBounds := by
  intro S Λ P m M T D a u h
  exact h.service

theorem successful (θ : Params) : Successful θ :=
  success_of_count (fun p => SumsetModerate.setting_bound θ p)

theorem transfer_at {ε α : ℝ} (he : 0 < ε) (he' : ε < epsilonCut)
    (ha : exponentCut < α) (θ : Params) : TransferAt ε α θ :=
  MaskInduction.in_transfer (previous he he' ha θ (scales_exist θ) pair_bounds (successful θ))

theorem transfer : PilotTransfer.Transfer :=
  transfer_of_success scales_exist pair_bounds successful

/-- The single pair of parameters used here is independent of n. -/
theorem finite_of_bounds {ε α : ℝ} {θ : Params} {X : ℕ → Pilot}
    (he : 0 < ε) (he' : ε < epsilonCut) (ha : exponentCut < α)
    (h : ExperimentBounds ε α θ X) : ∃ C : ℕ, LinearWord.FiniteLinear C :=
  PilotTransfer.finite_at (transfer_at he he' ha θ.enlarge) (h.construction he)

theorem order_of_bounds {ε α : ℝ} {θ : Params} {X : ℕ → Pilot}
    (he : 0 < ε) (he' : ε < epsilonCut) (ha : exponentCut < α)
    (h : ExperimentBounds ε α θ X) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      n ≤ 2 * Erdos1183.f n ∧ Erdos1183.f n ≤ (2 * C) * n := by
  obtain ⟨C,hC⟩ := finite_of_bounds he he' ha h
  exact ⟨C,LinearWord.order_of_finite hC⟩

theorem order_of_experiments (h : PilotTransfer.Experiments) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      n ≤ 2 * Erdos1183.f n ∧ Erdos1183.f n ≤ (2 * C) * n :=
  PilotTransfer.order_of_experiments transfer h

#print axioms epsilonCut_value
#print axioms exponentCut_value
#print axioms scales_exist
#print axioms pair_bounds
#print axioms successful
#print axioms transfer_at
#print axioms transfer
#print axioms finite_of_bounds
#print axioms order_of_bounds
#print axioms order_of_experiments

end TransferConnect
