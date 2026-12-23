import LabelPrefixMarkers
import LabelPrefixLift
import MarkerRealPrefix

/-!
# Realized words and internal segments

The ordered marker inputs come from the same finite experiment.
The full record is aligned with the unordered marker line. For an
internal segment the layout is the identity on its original Fin type,
so the prescribed cyclic ordering is unchanged at every stage.
-/

set_option autoImplicit false
open Finset MarkerReal LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V : Type} [DecidableEq L] (E : Experiment L)
  (K : Keys L V E.N) (hK : K.slow = E.slow)

theorem aligned : Aligned (E.fullFamily K hK) E.word :=
  ⟨E.full_distinct K hK,fun _ => rfl⟩

def layout : Layout (E.cutFamily K hK) E.piece where
  order _ := Equiv.refl _
  agree _ _ := rfl

theorem position (a : E.D) (j : ↥(E.piece a).keep) :
    (layout E K hK).idx a j.val = E.position a j := rfl

theorem recorded_omissions (w : E.W) :
    (E.word w).omitted.card ≤ (E.early w.val.scale).card :=
  card_image_le.trans (E.omitted_card _ _ _)

theorem in_anchors (w : E.W) (j : ℕ) (hj : j < w.val.len) :
    j ∉ E.omitted w.val.scale w.val.len w.val.code ↔
      w.val.letter j ∈ (E.word w).anchors := by
  constructor
  · intro hn
    apply mem_sdiff.mpr
    refine ⟨mem_image_of_mem _ (mem_range.mpr hj),?_⟩
    intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    have h₁ := (mem_filter.mp hz).1
    exact hn ((E.distinct w h₁ (mem_range.mpr hj) he) ▸ hz)
  · intro h h'
    exact (mem_sdiff.mp h).2 (mem_image_of_mem _ h')

/-- The actual group for one scale, length and tier. -/
def block (J : L → ℕ) (m k : ℕ) (t : Tier E.H) : Group (E.fullFamily K hK) :=
  (aligned E K hK).block E.exceptional J m k t

theorem selected_scale (J : L → ℕ) (m k : ℕ) (t : Tier E.H)
    {w : E.W} (hw : (block E K hK J m k t).select w) : w.val.scale = m ∧ w.val.len = k :=
  ⟨hw.1,hw.2.1⟩

#print axioms aligned
#print axioms layout
#print axioms in_anchors
#print axioms selected_scale
end LabelPrefix
