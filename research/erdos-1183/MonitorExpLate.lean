import MonitorExpLateSlice
import StageRawLate

/-!
# The collected raw tests meet the single-stage hypotheses

Every scale contributing to the collection has the same designated
test stage. The labeling of a support by its scale preserves the raw
locality requirement even if that support recurs at different scales.
-/

set_option autoImplicit false
open Finset Real StageRaw
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {V β : Type} [LinearOrder V] {p : ℝ → V → β} {m i j M : ℕ} {C E : ℝ}

theorem rounded (hm : 2 ^ 250 ≤ m) (hj : j ≤ triggerEnd m) (hi : lateStage m = i) :
    1 ≤ m ∧ j ≤ i ∧ (j:ℝ) ≤ 0.990 * logb 2 m ∧ (i:ℝ) ≤ 0.994 * logb 2 m := by
  subst i
  have h : 1 ≤ m := Nat.one_le_two_pow.trans hm
  have hl := logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast h : 1 ≤ (m:ℝ))
  exact ⟨h,hj.trans (late_stage_bounds hm).1.le,
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity)),Nat.floor_le (by positivity)⟩

variable (D : Finset ℕ) (S : ∀ m, Slice p C E m)

theorem blocks : ScaleBlocks p (collect D S) Prod.snd Prod.fst := by
  intro a ha
  exact ((S a.1).fits a.2 (mem_collect.mp ha).2).block

theorem tests (hd : ∀ m ∈ D, M ≤ m ∧ lateStage m = i) :
    LateTests i M (K C) E (collect D S) Prod.snd Prod.fst where
  stage := fun a ha => (hd a.1 (mem_collect.mp ha).1).2
  lower := fun a ha => (hd a.1 (mem_collect.mp ha).1).1
  size := fun a ha => ((S a.1).fits a.2 (mem_collect.mp ha).2).size
  markers := fun a ha => ((S a.1).fits a.2 (mem_collect.mp ha).2).marker
  count := fun v m _ _ => collect_count D S v m

#print axioms rounded
#print axioms tests
#print axioms blocks

end MonitorExp.Late
