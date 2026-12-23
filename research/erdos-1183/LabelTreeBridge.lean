import LabelTreeRows
import StageChainSupport
import StageRawIncidence

/-!
# Tree inputs for the raw law and the deferral estimates

The stage API asks for one bound on the lengths of all witness tables
and for a covered introduction subplan for each row. For any finite
stage, its row data and single-block condition provide both with
constant 8 max(1,C) and power five. These inputs are shared by
the raw tests and the chain argument, with the same reversal blocks.
-/

set_option autoImplicit false
open Finset StageBudgets PredictableSigns StageRaw StageChain
open scoped Classical
noncomputable section

namespace LabelTree.Realization

variable {V I α : Type} [Fintype V] [LinearOrder V] [DecidableEq I]
  {P : ℕ → V → α} (R : Realization P)
  {S : Stage V I ℝ} {m : I → ℕ} {sheet sep : I → Prop} {j M : ℕ} {C : ℝ}

theorem lengths (h : RowData S R.p j M m sheet sep C) :
    Lengths S (R.D S m) m (8 * max 1 C) 5 :=
  R.table_lengths S m (max 1 C)
    (fun i hi => (show 1 ≤ 2 ^ j from Nat.one_le_two_pow).trans
      ((le_max_left _ _).trans (h.lower i hi)))
    (h.support (le_max_left _ _) (le_max_right _ _))

theorem intro_scale (h : ScaleBlocks R.p S.priority.toFinset (supp S) m) :
    Intro S R.t (R.D S m) :=
  R.intro S m (fun i hi => h i (List.mem_toFinset.mpr hi))

#print axioms lengths
#print axioms intro_scale

end LabelTree.Realization
