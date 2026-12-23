import RealizedLabelsParameters
import MatrixProbReady

/-!
# Numerical inputs for matrix repetitions

The dimension choices give all deterministic rank conditions in
MatrixProb.Plan. The atom constant may be any real number at least
one. In particular the Fejér weight can be substituted into weight_plan.
-/

set_option autoImplicit false
noncomputable section

namespace RealizedLabels.Dimensions
variable {ε : ℝ} (D : Dimensions ε)

theorem matrix_plan {C : ℝ} (hC : 1 ≤ C) : MatrixProb.Plan D.s D.c ρ C :=
  ⟨D.side,D.even,D.c_pos.le,rho_pos,rho_unit,D.large.le,hC⟩

theorem weight_plan {w : ℝ} (hw : 1 ≤ w) : MatrixProb.Plan D.s D.c ρ ((2*w)^D.s) :=
  D.matrix_plan (one_le_pow₀ (by linarith only [hw] : (1:ℝ) ≤ 2*w))

#print axioms matrix_plan
#print axioms weight_plan

end RealizedLabels.Dimensions
