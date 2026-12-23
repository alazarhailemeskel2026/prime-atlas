import MonitorMergeGeometry
import LabelPrefixFixed
import MonitorExpPrepare

/-!
# Segment rows for the realized alphabet

Combine the block bound from the original progression, the budget
for paths through a single site and the four-site geometric estimate.
The resulting rows satisfy the segment request at every stage.
-/

set_option autoImplicit false
open Finset MarkerReal LabelTree MonitorLists
open LocalDeletion.Marker.Data (balance Constants Segments)
open scoped Classical
noncomputable section
namespace MonitorMerge

variable {L V σ γ : Type} [DecidableEq L] [LinearOrder V] [Fintype σ]
  (E : Experiment L) (K : LabelPrefix.Keys L V E.N) (hK : K.slow = E.slow)
  (R : Realization (levels (fun r v => E.upper r (K.forget v))))
  {S : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}

theorem realized_segments (f : ∀ d, ↥(E.piece d).keep → Fin (E.piece d).M)
    {c : Constants} {C : ℝ} (scales : Finset ℕ)
    (hs : Segments E.piece c E.M) (hu : StageRaw.Nested E.upper)
    (H : LabelPrefix.Meaning K E.upper S M) (ret : RealizedLabels.Retained E.c S M)
    (hp : MonitorExp.Late.Volume K)
    (hm : ∀ m ∈ scales, 16 ≤ m) (h₀ : ∀ m ∈ scales, E.c.start ≤ m)
    (hU : ∀ m ∈ scales, E.c.U m ≤ 2*m) (hcov : ∀ m ∈ scales, GeoLabel.Covers m)
    (hc : c.K + 1 / Real.log 2 + 6*770 ≤ C)
    (hc' : LabelPrefix.Frame.fixedRate (Fintype.card σ) + 1 / Real.log 2 ≤ C) :
    ∀ m ∈ scales, ∀ i : ℕ, 2^i ≤ m → ∀ e : V → Prop,
      ∃ (α : Type) (F : LightFamily α V), F.Bounds R.p m C ∧ segment E K hK f i m e (F.light i m) := by
  refine segment_choice E K hK f scales hs (by norm_num : (0:ℝ) ≤ 770) hp hc hc' ?_ ?_
  · intro m h i hi
    have hpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 16) (hm m h)
    exact LabelPrefix.side_four E K hK H ret (hm m h) (h₀ m h) (hU m h) (hcov m h)
      (dyadic_le hpos hi) le_rfl
  · intro m _ i _
    exact side_block E K R hu H ret i

#print axioms realized_segments
end MonitorMerge