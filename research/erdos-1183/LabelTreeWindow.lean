import LabelTreeClass
import RealizedLabelsWindow
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Agreement of the window and monitor class formulas

Both formulas give the same tagged class, including when the power
cutoff is attained exactly. In a realized window, the earlier-draw
labels can therefore be read directly from the same monitor sites.
-/

set_option autoImplicit false
open RealizedLabels Real
open scoped Classical
noncomputable section

namespace LabelTree

variable {β D : Type} {N m : ℕ}

/-- Equality is on the early side of both conventions. -/
theorem stage_cut_iff (hm : 1 ≤ m) (j : ℕ) :
    ((2 ^ j : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.76 : ℝ) ↔
      (j : ℝ) ≤ 76/100 * logb 2 m := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast,
    ← le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (rpow_pos_of_pos hp _),
    logb_rpow_eq_mul_logb_of_pos hp]
  norm_num

theorem potential_eq (f : ℕ → β) (Q P : ℕ → ℕ) (U : ℝ → Sites N f → D)
    (hm : 1 ≤ m) (j n : ℕ) :
    readClass U Prod.fst m j (stage N f Q P j n) =
      potential f Q P (U ((m : ℝ) ^ (8/10 : ℝ))) (76/100 * logb 2 m) j n := by
  simp only [readClass, potential, stage_cut_iff hm j, stage_slow,
    show (0.80 : ℝ) = 8/10 by norm_num]

theorem read_refines (f : ℕ → β) (Q P : ℕ → ℕ) (U : ℝ → Sites N f → D)
    (hm : 1 ≤ m) {x y j l : ℕ} (hx : x < N) (hy : y < N) (hj : j ≤ l)
    (he : readClass U Prod.fst m l (stage N f Q P l x) =
      readClass U Prod.fst m l (stage N f Q P l y)) :
    readClass U Prod.fst m j (stage N f Q P j x) =
      readClass U Prod.fst m j (stage N f Q P j y) := by
  simp only [potential_eq f Q P U hm] at he ⊢
  exact potential_refines f Q P _ _ hx hy hj he

#print axioms stage_cut_iff
#print axioms potential_eq
#print axioms read_refines

end LabelTree
