import MarkerRealCounts
import MonitorMergeCarry
import MonitorMergeRates

/-!
# Uniform room for the realized marker charges

The calibrated matrix and the fixed threshold give the numerical
bounds required for every regular and repeated tier. The early-card
bound comes from the same upper endpoint as the marker experiment.
-/

set_option autoImplicit false
open Filter RealizedLabels StageLaw
open LocalDeletion.Marker.Data (Constants repeatCost)
open scoped Classical Topology
noncomputable section

namespace MonitorMerge

variable {ε C : ℝ} {D : Dimensions ε} {L V σ γ : Type} [Fintype σ] {M : GeoLabel.Table σ γ}

theorem room_of_record (E : MarkerReal.Experiment L)
    (K : LabelPrefix.Keys L V E.N) (p : Constants)
    (hv : MonitorExp.Late.Volume K) (h : PriceRoom D C E.M)
    (hcal : MarkerReal.Calibrated M D.c) (ha : E.c.α = D.α) (hl : E.c.lower = D.lower)
    (hs : Fintype.card σ = D.s)
    (he : ∀ m ≥ E.M, 1 ≤ m ∧ MarkerReal.Window m (E.c.U m))
    (hbound : ∀ m, E.early m = M.early (E.c.U m))
    (hr : E.ratio = ratio) (hp : p.c = D.c) :
    FullRoom E K (E.account (MarkerReal.B M E.c)) p D.lower C := by
  refine ⟨h.large,hv,hl.ge,h.margin,?_,?_,?_⟩
  · intro m hm
    rw [hbound,← Fintype.card_coe]
    exact M.early_card (he m hm).2.high
  · intro m hm d
    exact h.regular_cost hcal ha hs hm (he m hm).1 (he m hm).2 d.val
  · intro m _
    rw [hr,hl]
    exact repeated_cost D p hp m

#print axioms room_of_record
end MonitorMerge