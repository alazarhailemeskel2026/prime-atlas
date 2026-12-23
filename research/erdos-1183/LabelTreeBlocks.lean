import LabelTreeOrder
import LabelTreeRound

/-!
# Simultaneous realization of signing blocks

The order, reversal blocks, and local introduction plans are chosen
before any raw signs. A block code is the first leaf of its class.
All comparisons of old labels are transferred by the exact equivalence
in code_iff. Both the raw-law block scale and the row-introduction
scales use the same rounded partition.
-/

set_option autoImplicit false
open Finset StageBudgets PredictableSigns StageRaw
open scoped Classical
noncomputable section

namespace LabelTree

variable {V α : Type} {P : ℕ → V → α}

/-- Geometry of the simultaneous signing plan and the ordered block codes. -/
structure Realization [LinearOrder V] (P : ℕ → V → α) where
  t : Plan V
  p : ℝ → V → V
  sorted : t.sites.Pairwise (· < ·)
  empty : Plan.empty.Inside t
  code_iff : ∀ r v w, p r v = p r w ↔ P (index r) v = P (index r) w
  nested : Nested p
  mono : ∀ r, Monotone (p r)
  branch : ∀ r v, ∃ b : Plan V, b.Inside t ∧ b.depth ≤ index r + 1 ∧
    ∀ w, w ∈ b.sites ↔ p r w = p r v

/-- A single order and plan for all scales and histories. -/
theorem realization_exists [Fintype V] (hn : Coarsens P) :
    ∃ o : LinearOrder V, letI := o; Nonempty (Realization P) := by
  obtain ⟨t,h⟩ := layout_exists hn
  obtain ⟨o,ho⟩ := h.order
  letI := o
  refine ⟨o, ⟨⟨t, fun r => leader (P (index r)), ho, h.empty, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact fun _ => leader_iff _
  · intro r s hrs u v e
    exact (leader_iff _ _ _).mpr (hn (index_mono hrs) ((leader_iff _ _ _).mp e))
  · exact fun r => h.monotone ho (index r)
  · intro r v
    obtain ⟨b,hb,hd,hw⟩ := h.block (index r) v
    exact ⟨b,hb,hd,fun w => (hw w).trans (leader_iff _ _ _).symm⟩

namespace Realization

variable [LinearOrder V] (R : Realization P)

theorem blocks (r : ℝ) : PlanBlocks R.t (R.p r) := by
  intro v
  obtain ⟨b,hb,_,hw⟩ := R.branch r v
  exact ⟨b,hb,hw⟩

theorem complete (v : V) : v ∈ R.t.sites := by
  obtain ⟨b,hb,hw⟩ := R.blocks 1 v
  exact hb.mem ((hw v).mpr rfl)

theorem stage_blocks (n : ℕ) : PlanBlocks R.t (stageBlocks R.p n) :=
  R.blocks (introCut (n^2))

theorem stage_mono (n : ℕ) : Monotone (stageBlocks R.p n) :=
  R.mono (introCut (n^2))

/-- A local plan is always inside the tree and short. It covers S
when S lies in one class at the selected level. -/
private theorem sub_exists (r : ℝ) (S : Finset V) :
    ∃ b : Plan V, b.Inside R.t ∧ b.depth ≤ index r + 1 ∧
      ((∀ v ∈ S, ∀ w ∈ S, R.p r v = R.p r w) → S ⊆ b.sites.toFinset) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨.empty,R.empty,Nat.zero_le _,fun _ => empty_subset _⟩
  obtain ⟨b,hb,hd,hw⟩ := R.branch r x
  exact ⟨b,hb,hd,fun h _ hy => List.mem_toFinset.mpr ((hw _).mpr (h _ hy x hx))⟩

def cut (r : ℝ) (S : Finset V) : Plan V := (R.sub_exists r S).choose

theorem cut_inside (r : ℝ) (S : Finset V) : (R.cut r S).Inside R.t :=
  (R.sub_exists r S).choose_spec.1

theorem cut_depth (r : ℝ) (S : Finset V) : (R.cut r S).depth ≤ index r + 1 :=
  (R.sub_exists r S).choose_spec.2.1

theorem cut_cover (r : ℝ) (S : Finset V)
    (h : ∀ v ∈ S, ∀ w ∈ S, R.p r v = R.p r w) : S ⊆ (R.cut r S).sites.toFinset :=
  (R.sub_exists r S).choose_spec.2.2 h

end Realization

#print axioms realization_exists
#print axioms Realization.stage_blocks
#print axioms Realization.cut_cover

end LabelTree
