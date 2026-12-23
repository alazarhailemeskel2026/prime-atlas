import MonitorExpAssign

/-!
# Realizing both families from common geometric bounds

The geometry for a single class is uniform over all stages with
2^i ≤ m. It can serve both series of weighted rows and the late
request. Only a full-interval request depends on membership in the
set of chosen scales.
-/

set_option autoImplicit false
open Finset MonitorLists StageRaw
open LocalDeletion.Marker.Data (Tier)
open scoped Classical
noncomputable section
namespace MonitorExp.Classes.Choices

variable {L W X V δ H β : Type} {N : ℕ}
  {k : LabelPrefix.Keys L V N} {F : LabelPrefix.Family k W X}
  [LinearOrder V] [Fintype X] {A : Choices F H}
  {p : ℝ → V → δ} {C E : ℝ} {m M₀ : ℕ}

/-- For ordinary words both amplitudes use the same fixed geometric
test system. Tested lengths and tiers may be arbitrary subsets of
the catalogue. -/
theorem valid [Fintype W] [Fintype V]
    (hm : 2 ^ 250 ≤ m) (hC : 3080 ≤ C)
    (hv : Late.Volume k) (h : MonitorExp.Bounds C m)
    (hd : F.Distinct) (hp : (LabelPrefix.poly m:ℝ) ≤ (2:ℝ)^r m)
    (hc : ∀ a, -1 < A.amplitude m a ∧ A.amplitude m a < 1)
    (ht : lateStage m ≤ A.stop m true) (hh : ∀ a, 2 ^ A.stop m a ≤ m)
    (hcount : ((tags (A.classes m) m).card:ℝ) ≤ classCount C m)
    (h₀ : ∀ l ≤ m, ∀ t ∈ tiers (A.classes m), ∀ u,
      (((A.group m l t).initial u).card:ℝ) ≤ (2:ℝ) ^ (A.base m t + r m))
    {cls : ℕ → V → β} {lim : ℕ}
    (hf : ∀ l ≤ m, ∀ t ∈ tiers (A.classes m), ∀ i, 2^i ≤ m →
      Fixed (A.group m l t) p i m C (cls i) lim) :
    A.Valid p C E m := by
  refine ⟨hcount,?_,?_⟩
  · intro l hl t hT a _ b
    refine ⟨Demand.feasible (A.group m l t) (cls := cls) (lim := lim)
      h (hc a) b hd (h₀ l hl t hT) hp ?_,hh a⟩
    intro i hi
    exact hf l hl t hT i ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (hh a))
  · intro l hl t hT _ _ j hj b
    exact Late.Need.feasible _ hm hC hj
      (hj.trans ((late_stage_bounds hm).1.le.trans ht)) hv
      (hf l hl t hT _ (late_stage_bounds hm).2.1) (hc true) b

variable {D : Finset ℕ}

def central (h : ∀ m ∈ D, A.Valid p C E m) (m : ℕ) : Requests p m C :=
  if hD : m ∈ D then (h m hD).requests else
    { U := ∅
      count := by
        rw [card_empty,Nat.cast_zero]
        exact (classCount_pos C m).le
      feasible := by simp
      stop := by simp }

theorem central_eq (h : ∀ m ∈ D, A.Valid p C E m) (hm : m ∈ D) :
    central h m = (h m hm).requests := by
  rw [central,dif_pos hm]

theorem central_ordinary (h : ∀ m ∈ D, A.Valid p C E m) (hm : m ∈ D) :
    (central h m).U = A.ordinary m := by
  rw [central_eq h hm]
  rfl

theorem central_late (h : ∀ m ∈ D, A.Valid p C E m)
    (hC : 0 ≤ C) (ht : LateThreshold (Late.K C) E M₀) (lo : ∀ m ∈ D, M₀ ≤ m)
    (m : ℕ) (hm : m ∈ D) (u : StageLaw.Trace V) (e : V → Prop)
    (hu : ∀ j < lateStage m, (central h m).holds j u) :
    ∃ S : Late.Slice p C E m, Late.raw (A.jobs p C E) m u e S.tests := by
  rw [central_eq h hm] at hu
  exact (h m hm).holds_late hC ht (lo m hm) u e hu

#print axioms valid
#print axioms central_ordinary
#print axioms central_late
end MonitorExp.Classes.Choices