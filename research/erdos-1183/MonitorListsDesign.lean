import MonitorListsCatalogue
import MonitorListsProgram
import MonitorMergeSegment

/-!
# Realized scales and all three families of rows

Every relevant step d satisfies m ≤ d < N. Index the program by
the interval [M,N) itself, including all scales at which some
family might have no members.
-/

set_option autoImplicit false
open Finset MonitorExp MonitorExp.Classes StageRaw StageLaw
open LocalDeletion.Marker.Data (Constants repeatCost)
open scoped Classical
noncomputable section

namespace MonitorLists

variable {L V δ : Type} [DecidableEq L] [LinearOrder V] {E : MarkerReal.Experiment L}
  {K : LabelPrefix.Keys L V E.N} {hK : K.slow = E.slow}
  {J : L → ℕ} {B : ℕ → E.H → ℝ} {c : Constants}
  {f : ∀ d, ↥(E.piece d).keep → Fin (E.piece d).M}
  {C Z ρ : ℝ} {p : ℝ → V → δ} {last : ℕ}

structure Design (E : MarkerReal.Experiment L) (K : LabelPrefix.Keys L V E.N)
    (hK : K.slow = E.slow) (J : L → ℕ) (B : ℕ → E.H → ℝ) (c : Constants)
    (f : ∀ d, ↥(E.piece d).keep → Fin (E.piece d).M)
    (ρ C Z : ℝ) (p : ℝ → V → δ) (last : ℕ) : Prop where
  height : E.N ≤ 2^last
  large : 1 ≤ C
  late : LateThreshold (Late.K C) Z E.M
  room : ∀ m ∈ Ico E.M E.N, MonitorExp.Bounds C m
  valid : ∀ m ∈ Ico E.M E.N,
    (catalogue E K hK J B (repeatCost c E.ratio) ρ).Valid p C Z m
  light : ∀ m ∈ Ico E.M E.N, ∀ i : ℕ, 2^i ≤ m → ∀ e : V → Prop,
    ∃ (α : Type) (F : MonitorMerge.LightFamily α V), F.Bounds p m C ∧
      MonitorMerge.segment E K hK f i m e (F.light i m)

namespace Design

variable (D : Design E K hK J B c f ρ C Z p last)

def stage : StagePlan p C Z E.M last where
  scales := Ico E.M E.N
  lower _ hm := (mem_Ico.mp hm).1
  upper _ hm := (mem_Ico.mp hm).2.trans_le D.height
  big := D.large
  room := D.room
  requests := Choices.central D.valid
  segment := MonitorMerge.segment E K hK f
  raw := Late.raw ((catalogue E K hK J B (repeatCost c E.ratio) ρ).jobs p C Z)
  light := D.light
  late := Choices.central_late D.valid (le_trans zero_le_one D.large) D.late
    (fun _ hm => (mem_Ico.mp hm).1)

theorem run_scale {a : MarkerReal.Run} (h : a.Valid E.c E.N E.M) :
    a.m ∈ D.stage.scales := by
  refine mem_Ico.mpr ⟨h.large,?_⟩
  have hl := h.length
  have hxd : a.x+a.d < E.N := by simpa [MarkerReal.Run.pos] using h.fits 1 (by omega)
  have hm := h.step.1
  have ht : a.m - 1 < 2^(a.m-1) := Nat.lt_two_pow_self
  omega

theorem full_scale (a : E.X) : a.val.m ∈ D.stage.scales :=
  D.run_scale (E.word_ok a).1

theorem side_scale (a : E.Y) : a.val.m ∈ D.stage.scales :=
  D.run_scale (E.side_ok a).valid

#print axioms stage
#print axioms run_scale
end Design
end MonitorLists
