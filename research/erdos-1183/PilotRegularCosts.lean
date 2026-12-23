import PilotRegular
import PilotRegularDyadic
import PilotTransferDefectBounds

/-!
# Pilot weights from the finite long and short tests

The only probabilistic hypotheses are a finite stationary law and the
one-color tests of PilotTransfer. All constants in this file are
independent of the box, the dyadic truncation, the color and the law.
The pointwise majorization and local regularity statements hold for
every profile, including outcomes of weight zero.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open PilotTransfer PilotTransfer.DefectSystem

variable {S : DefectSystem} {X : Pilot} {J : Finset ℕ} {C : ℝ} {m r : ℕ}

/-- One additional unit of tail decay pays for summing all scales. -/
theorem weight_moment_of_tail (hC : 0 ≤ C)
    (ht : ∀ j ∈ J, (2:ℝ) ^ ((1000*m+1)*j) * X.prob (S.bad J j) ≤ C) :
    X.expect (fun P => S.weight J P ^ m) ≤ 2 ^ m * (1 + 2*C) := by
  apply layer_moment J (S.bad J)
  have h (j : ℕ) (hj : j ∈ J) :
      (2:ℝ) ^ (1000*m*j) * X.prob (S.bad J j) ≤ C * ((2:ℝ) ^ j)⁻¹ :=
    trade_power (X.prob_nonneg _) (by rw [Nat.add_mul, Nat.one_mul]) (ht j hj)
  apply le_trans (sum_le_sum h)
  rw [← mul_sum, mul_comm (2:ℝ) C]
  exact mul_le_mul_of_nonneg_left (geometric J) hC

/-- Pointwise at every translated site of any profile. -/
theorem weight_regular (S : DefectSystem) (J : Finset ℕ) (hr : 0 < r) (P : Profile) :
    RegularAt (S.weight J) (cost (S.weight J) r) r P := by
  apply cost_regular hr (S.one_le_weight J)
  refine (S.weight_bounded J).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨translate x P, rfl⟩

/-- The explicit mean bound when a single prescribed tail is available. -/
theorem weight_cost_of_tail (hs : X.Stationary) (hr : 0 < r) (hC : 0 ≤ C)
    (ht : ∀ j ∈ J, (2:ℝ) ^ ((2000*r+1)*j) * X.prob (S.bad J j) ≤ C) :
    X.expect (cost (S.weight J) r) ≤ 1 + 2 * Real.sqrt (3 * (2 ^ (2*r) * (1 + 2*C))) := by
  apply cost_mean hs hr
  apply weight_moment_of_tail hC
  rw [show 1000*(2*r)=2000*r by omega]
  exact ht

/-- Uniform upper bound for the m-th power of the dyadic weight. -/
def momentCost (ε : ℝ) (θ : Params) (m : ℕ) : ℝ :=
  2 ^ m * (1 + 2 * badCost ε θ (1000*m+1))

theorem weight_moment (hs : X.Stationary) (ht : S.Law X) (hj : ∀ j ∈ J, S.Large j) (m : ℕ) :
    X.expect (fun P => S.weight J P ^ m) ≤ momentCost S.ε S.θ m :=
  weight_moment_of_tail (badCost_nonneg _ _ _) fun j _ => bad_bound hs ht hj j _

/-- Uniform upper bound for the expected maximal-function weight. -/
def meanCost (ε : ℝ) (θ : Params) (r : ℕ) : ℝ :=
  1 + 2 * Real.sqrt (3 * momentCost ε θ (2*r))

theorem meanCost_nonneg (ε : ℝ) (θ : Params) (r : ℕ) : 0 ≤ meanCost ε θ r := by
  unfold meanCost
  positivity

/-- Full finite version of the weight lemma of §6.1. -/
theorem pilot_weights (hs : X.Stationary) (ht : S.Law X)
    (hj : ∀ j ∈ J, S.Large j) (hr : 0 < r) :
    X.expect (cost (S.weight J) r) ≤ meanCost S.ε S.θ r ∧
      ∀ P, RegularAt (S.weight J) (cost (S.weight J) r) r P :=
  ⟨cost_mean hs hr (weight_moment hs ht hj (2*r)), weight_regular S J hr⟩

#print axioms weight_cost_of_tail
#print axioms weight_moment
#print axioms pilot_weights
end PilotRegular
