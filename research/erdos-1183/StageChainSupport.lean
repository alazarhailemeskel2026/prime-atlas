import StageChainRows

/-!
# A single size bound for the two kinds of row support

Use the same upper bound for the leaves per row when counting witness
tables, regardless of whether the row is a list or an individual.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns

variable {V I β : Type} [LinearOrder V] [Fintype V] [DecidableEq I]
  {P : Stage V I ℝ} {p : ℝ → V → β} {C K : ℝ} {m : I → ℕ} {j M : ℕ}
  {sheet sep : I → Prop}

theorem RowData.support (H : RowData P p j M m sheet sep C)
    (hK : 1 ≤ K) (hCK : C ≤ K) (i : I) (hi : i ∈ P.priority) :
    ((supp P i).card : ℝ) ≤ K * (m i:ℝ)^3 := by
  by_cases h : sheet i
  · exact (H.big i hi h).trans (mul_le_mul_of_nonneg_right hCK (by positivity))
  have h1 : 1 ≤ m i := (show 1 ≤ 2^j from Nat.one_le_two_pow).trans ((le_max_left _ _).trans (H.lower i hi))
  have hx : 1 ≤ (m i:ℝ) := by exact_mod_cast h1
  refine (Nat.cast_le.mpr (H.small i hi h)).trans (le_trans ?_
    (le_mul_of_one_le_left (by positivity) hK))
  simpa only [pow_one] using (pow_le_pow_right₀ hx (by decide : 1 ≤ 3))

#print axioms RowData.support

end StageChain