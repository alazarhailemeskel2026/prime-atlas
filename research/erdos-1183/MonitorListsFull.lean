import MonitorListsDesign
import MonitorMergeStage

/-!
# The two balance requests for each full word
-/

set_option autoImplicit false
open Finset MonitorExp MonitorExp.Classes StageRaw StageLaw
open LocalDeletion.Marker.Data (Constants Tier repeatCost)
open scoped Classical
noncomputable section

namespace MonitorLists.Design

variable {L V δ : Type} [DecidableEq L] [LinearOrder V] {E : MarkerReal.Experiment L}
  {K : LabelPrefix.Keys L V E.N} {hK : K.slow = E.slow}
  {J : L → ℕ} {B : ℕ → E.H → ℝ} {c : Constants}
  {f : ∀ d, ↥(E.piece d).keep → Fin (E.piece d).M}
  {C Z ρ : ℝ} {p : ℝ → V → δ} {last : ℕ}

omit [LinearOrder V] in
theorem selected_tier {m k : ℕ} {t : Tier E.H} {w : E.W}
    (h : (LabelPrefix.block E K hK J m k t).select w) :
    t ∈ tiers (codes E m) := by
  have hz := MonitorExp.Classes.member E (w := w) (m := m) h.1
  cases t with
  | poor z =>
    have he : E.matrix w = z := h.2.2.1.2.1
    rw [← he]
    exact Classes.poor hz
  | supplied z =>
    have he : E.matrix w = z := h.2.2.1.2.1
    rw [← he]
    exact Classes.supplied hz
  | repeated => exact Classes.repeated _

theorem full_requests (D : Design E K hK J B c f ρ C Z p last) :
    MonitorMerge.FullRequests E K hK J B c (fun m => (D.stage.requests m).U) := by
  intro a _ t ht b
  exact balance_charges D.valid (D.full_scale a) (E.word_ok a).1.short (selected_tier ht) b

#print axioms full_requests
end MonitorLists.Design
