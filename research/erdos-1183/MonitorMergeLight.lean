import MonitorMergeRead
import MonitorListsCollect
import MonitorMergeIndex

/-!
# Pointwise caps at a stage of a complete signing experiment

The assembled priority list contains every requested test. With the
matching history-dependent decision rule this applies directly to
the light position bound for a complete signing. The rule may depend
on all previous sign vectors.
-/

set_option autoImplicit false
open Finset MonitorLists StageLaw StageChain StageRaw
open scoped Classical
noncomputable section

namespace MonitorMerge.Rows

variable {V β : Type} [LinearOrder V] [Fintype V] {p : ℝ → V → β} {j M : ℕ} {C : ℝ}
  (R : Rows p j M C) {t : StageBudgets.Plan V} {D : Index V → StageBudgets.Plan V}

theorem pass_kind (h : Intro R.stage t D) (x : PredictableSigns.Config V) (m : ℕ)
    (k : Kind) :
    PassAll ((R.data m).tests k) (sample (R.stage.keep t) x) :=
  fun _ hr => R.pass_intro hr h x

theorem pass_scale (h : Intro R.stage t D) (x : PredictableSigns.Config V) {m : ℕ}
    (hm : m ∈ R.scales) (k : Kind) :
    PassAll ((R.atScale m hm).tests k) (sample (R.stage.keep t) x) := by
  rw [← R.data_eq hm]
  exact R.pass_kind h x m k

theorem pass_decision (S : Signing ℕ V ℕ) (w : History ℕ V) (h : Intro R.stage t D)
    (hd : S.decision j (before S.base j w) = R.stage.keep t) (m : ℕ) (k : Kind) :
    PassAll ((R.data m).tests k) (sample (S.decision j (before S.base j w)) (w j)) := by
  rw [hd]
  exact R.pass_kind h (w j) m k

theorem light (S : Signing ℕ V ℕ) (w : History ℕ V) (h : Intro R.stage t D)
    (hd : S.decision j (before S.base j w) = R.stage.keep t)
    (m x d : ℕ) (U : Finset ℕ)
    (hi : Set.InjOn (fun l => S.index j (x + l*d)) (activeIndices S j w (fun l => x+l*d) U))
    (hr : Light S j w (fun l => x+l*d) U m (R.data m).light) (b : Bool) :
    (∏ l ∈ U, factor (1/2) b (S.read j (x+l*d) w)) ≤
      (2:ℝ)^((m:ℝ)^(0.94:ℝ) + gamma j * U.card) :=
  light_row S j w (fun l => x+l*d) U hi
    (R.pass_decision S w h hd m Kind.light) hr b

#print axioms pass_scale
#print axioms light

end MonitorMerge.Rows
