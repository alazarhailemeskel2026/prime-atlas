import MonitorListsFull
import MonitorListsWindow
import MonitorMergeRealized
import RealizedLabelsCosts
import RealizedLabelsFinish

/-!
# Completion of the finite pilot construction

A single set of thresholds works for all interval lengths. All
realized tests depend only on earlier outputs. No sentinel value
or deferral decision is part of the initial matrix draw.
-/

set_option autoImplicit false
open Filter Finset GeoLabel ForcedWord RealizedLabels MonitorExp
open scoped Classical
noncomputable section
namespace MonitorLists

variable {ε A : ℝ}

theorem assembly (D : Dimensions ε) (A : ℝ) : RealizedLabels.Assembly D A := by
  intro u G a k _ _
  obtain ⟨C,hC⟩ := rates D G.first
  obtain ⟨M₁,h₁⟩ := space_after C hC.big
  obtain ⟨M₂,h₂⟩ := MonitorMerge.price_room_after D C hC.big
  obtain ⟨M₃,h₃⟩ := priced_after u G k
  obtain ⟨M₄,h₄⟩ := eventually_atTop.mp (Incidence.scale_eventually D.lower_pos C)
  obtain ⟨S,_,_⟩ := schedule_after 0 0
  refine ⟨C,2,C,unitCost u,hC.big,(by norm_num : (0:ℝ) ≤ 3080).trans hC.big,
    unitCost_pos u,S,?_⟩
  intro j₀ M₀
  let t := max M₀ (max (max M₁ M₂) (max M₃ M₄))
  refine ⟨t,le_max_left _ _,?_⟩
  intro c hl hα hB hshift ht _ he htune N w ret v X hX hdy _
  have h : max (max M₁ M₂) (max M₃ M₄) ≤ c.start :=
    (le_max_right _ _).trans_eq ht.symm
  simp only [max_le_iff] at h
  have hp : Priced u c S w.table N X (unitCost u) := by
    intro x m d k' hw
    exact h₃ c hl hα hB hshift h.2.1 N a w S X hX hdy hw
  intro o
  letI := o
  intro R
  have L := row_design u v R hC (h₁ c.start h.1.1) he htune.block.late
    w.calibrated (Fintype.card_fin D.s) ret
  refine ⟨ℕ × Finset (Prefix S w.table N),StagePlan.recipe v.outline N L.stage,
    StagePlan.build v.outline N L.stage,?_,?_⟩
  · exact MonitorMerge.marked_certified (R := R) v L.stage (h₂ _ h.1.2) he
      w.calibrated hα hl (Fintype.card_fin D.s)
      L.full_scale L.side_scale L.full_requests rfl
  refine hp.paid ?_
  intro T ha x m d k' step
  have hs : Incidence.Scale c.lower C m := by
    rw [hl]
    exact h₄ m (h.2.2.trans step.start)
  refine ⟨WindowMoment.Schedule.supplyAt (records S w.table c N) v.first x m d k',?_⟩
  intro y hy _ clear b
  exact window L htune.block le_rfl ha hy step hs
    (he.ready.ready m step.start).edge.high (visible hX m step.start) clear b

theorem experiments : PilotTransfer.Experiments :=
  pilot_experiments fun _ A _ _ _ D => assembly D A

#print axioms assembly
#print axioms experiments
end MonitorLists
