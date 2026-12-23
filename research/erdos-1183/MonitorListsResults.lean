import MonitorListsProgram
import WindowMomentRequests

/-!
# Reading the recorded bounds on one realized history

At every scale the invariant holds on the final trace. At the late
stage the extra tests are read on the truncated trace at which they
were chosen. Their balanced sign bounds hold on the actual raw output.
-/

set_option autoImplicit false
open Finset MonitorExp StageLaw
open scoped Classical
noncomputable section

namespace MonitorLists.StagePlan
variable {V α : Type} [LinearOrder V] [Fintype V] {P : ℕ → V → α}
  {R : LabelTree.Realization P} {C Z : ℝ} {M N m i j₀ : ℕ}
  {F : Outline V} {A : StagePlan R.p C Z M F.last}
  {T : Outline.Charts R (ℕ × Finset V) (4*C) M} {w : History ℕ V}

theorem on_trace (ha : F.Built (Late.K C) Z (recipe F N A) T)
    (hw : F.Admitted T w) (hm : m ∈ A.scales) (hi : i ∈ (F.program T).stages) :
    (A.requests m).holds i ((F.frame R (ℕ × Finset V) (4*C) M).trace N T w) :=
  Outline.from_prefix (E := A.holds) ha (mem_range.mp hi) w (hw.valid i) m hm

theorem on_late {jobs : ℕ → Finset (Late.Need V)}
    (ha : F.Built (Late.K C) Z (recipe F N A) T)
    (hc : LabelTree.Cutoff (4*C) (Late.K C) Z M j₀)
    (hw : F.Admitted T w) (hm : m ∈ A.scales) (hi : i ∈ (F.program T).stages)
    (he : StageRaw.lateStage m = i) (hr : A.raw = Late.raw jobs) :
    WindowMoment.Schedule.RawAt N m i jobs (F.frame R (ℕ × Finset V) (4*C) M) T w := by
  have h := (ha.inputs hi (hw.valid i)).2.1
  obtain ⟨_,S,ht,hs,hraw⟩ := h
  have hml : m ∈ A.atLate i := mem_filter.mpr ⟨hm,he⟩
  refine ⟨(S m).tests,?_,?_⟩
  · rw [← hr]
    exact hraw m hml
  intro U hU
  have hu : (m,U) ∈ (F.chosen T i w).tests := by
    rw [Outline.chosen,ht]
    exact Late.mem_collect.mpr ⟨hml,hU⟩
  have hb := ha.admitted_balanced hc hw hi hu
  rw [Outline.chosen,hs] at hb
  exact hb

#print axioms on_trace
#print axioms on_late
end MonitorLists.StagePlan
