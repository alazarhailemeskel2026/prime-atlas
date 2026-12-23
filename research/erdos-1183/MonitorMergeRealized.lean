import MonitorMergeStage
import MonitorMergePrices
import MonitorMergeGeometry
import RealizedLabelsOutline

/-!
# The pointwise certificate on a marked interval

Use the common marker experiment and the actual cubic keys. The tested
record and the unprojected high letters have the same regularity on
a progression inside the interval. Every admitted routed history then
provides the balance catalog needed by the signing theorem.
-/

set_option autoImplicit false
open Finset RealizedLabels
open scoped Classical
noncomputable section
namespace MonitorMerge

variable {ε C H : ℝ} {D : Dimensions ε} {σ γ : Type} [Fintype σ]
    {S : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}
    {N j : ℕ} {r : ForcedWord.Config}

theorem realized_room {V : Type}
    (K : LabelPrefix.Keys (Sites N (slow S M)) V N)
    (hv : MonitorExp.Late.Volume K)
    (h : PriceRoom D C r.start) (he : Early D j r.B r.shift r.start)
    (hcal : MarkerReal.Calibrated M D.c) (ha : r.α = D.α) (hl : r.lower = D.lower)
    (hs : Fintype.card σ = D.s) :
    FullRoom (records S M r N) K (charge S M r N) (parameters D j) D.lower C := by
  refine room_of_record (records S M r N) K (parameters D j) hv h hcal ha hl hs ?_
    (fun _ => rfl) rfl rfl
  intro m hm
  have ht := he.ready.ready m hm
  exact ⟨(by decide : 1 ≤ 16).trans ht.large,ht.edge⟩

theorem regular_inside {m x d k : ℕ}
    (hf : ForcedWord.Inside N x d k)
    (h : MonitorMerge.regular (records S M r N) m x d k) :
    RealizedLabels.regular S M m x d k :=
  regular_high (records S M r N) (keys S M N) (meaning S M r N)
    (keys_slow S M r N) hf h

variable [LinearOrder (Prefix S M N)] {R : LabelTree.Realization (Levels S M N)}

theorem marked_certified
    (v : Marked D j S M r N)
    (A : MonitorLists.StagePlan R.p C H r.start v.outline.last)
    (h : PriceRoom D C r.start) (he : Early D j r.B r.shift r.start)
    (hcal : MarkerReal.Calibrated M D.c) (ha : r.α = D.α) (hl : r.lower = D.lower)
    (hs : Fintype.card σ = D.s)
    (hmf : ∀ a : (records S M r N).X, a.val.m ∈ A.scales)
    (hms : ∀ a : (records S M r N).Y, a.val.m ∈ A.scales)
    (hreq : FullRequests (records S M r N) (keys S M N) (keys_slow S M r N)
      v.first (charge S M r N) (parameters D j) (fun m => (A.requests m).U))
    (hseg : A.segment = segment (records S M r N) (keys S M N) (keys_slow S M r N) v.rows) :
    v.outline.Certified r (MonitorExp.Late.K C) H
      (MonitorLists.StagePlan.recipe v.outline N A) N
      (site N (slow S M)) (RealizedLabels.regular S M) := by
  have hv : MonitorExp.Late.Volume (keys S M N) :=
    MonitorExp.Late.volume_of_modulus rfl
  have hr := realized_room (S := S) (r := r) (keys S M N) hv h he hcal ha hl hs
  have hstart : 2 ≤ r.lower*r.start := by rw [hl]; exact he.length
  intro T hT w hw hroute
  have hc := catalog_of_history (records S M r N) (keys S M N) (keys_slow S M r N)
    v.first (charge S M r N) (parameters D j) v.outline A v.rows hT hw
    (fun _ => rfl) (fun _ _ => rfl) hroute hmf hms hreq hseg v.segments v.result
    le_rfl le_rfl hr (records_complete S M r N) le_rfl hstart
  intro m x d k hm hd hf ho hk ht
  apply hc hm hd hf ho hk
  exact ht.imp_right fun hn hu => hn (regular_inside (r := r) hf hu)

#print axioms realized_room
#print axioms regular_inside
#print axioms marked_certified
end MonitorMerge