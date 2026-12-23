import WindowMomentRealized
import WindowMomentValues
import MarkerRealActual

/-!
# The deterministic monitor estimates on the actual experiment

On a complete experiment, the canonical schedule realizes the regular
record at each admissible start. The same history then gives the
two monitor estimates, using the main and late request families.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment
namespace Schedule

open MarkerReal RealizedLabels LabelPrefix LocalDeletion.Marker.Data

variable {σ γ V : Type} [Fintype σ]
    {G : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}
    {d k m N o : ℕ} {E : Experiment (Sites N (slow G M))}
    {F : GeoLabel.Aux (Slow G M)} {q r : ℕ → ℕ}

theorem monitor_regular_iff (hE : MarkerReal.Compatible G M N E)
    (hf : ForcedWord.Inside N o d k) :
    MonitorMerge.regular E m o d k ↔ Function.Injective (fun i : Fin k =>
      high G M ((m:ℝ)/E.ratio) (o+i.val*d)) :=
  regular_of_projections hE.slow hE.upper hf

variable [DecidableEq (Sites N (slow G M))]
    {K : Keys (Sites N (slow G M)) V E.N}
    {J : Sites N (slow G M) → ℕ} {x : Fin d}

/-- The factor and omission data of the canonical schedule agree by
definition. The supply predicate is read from the same slow word. -/
theorem canonical_witness {ρ : ℝ} {hρ : 0 < ρ} {regular : Fin d → Prop}
    (hE : MarkerReal.Compatible G M N E) (hK : K.slow = E.slow)
    (hfull : MonitorMerge.Complete E)
    (hh : Matches G M F q r N o m E.ratio
      (Incidence.canonical G M F N o m d k E.c ρ hρ regular (supplyAt E J o m d k)))
    (hm : E.M ≤ m) (hd : ForcedWord.AtScale m d) (hk : 2 ≤ k)
    (hmain : E.c.Main m k) (ho : E.c.ordinary m (o+x.val) d k)
    (hx : regular x)
    (hsmall : ((M.early (E.c.U m)).card:ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ))
    (hroom : 2*(m:ℝ)^(0.25:ℝ) < E.c.lower*m) :
    ∃ a : E.X, (Incidence.canonical G M F N o m d k E.c ρ hρ regular
      (supplyAt E J o m d k)).Witness o m x J E.word (E.fullFamily K hK) a
        (fun i z => MarkerReal.B M E.c i z.val) ∧
      ((E.word (E.base a)).omitted.card:ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ) :=
  witnessed hE.endpt hE.slow hE.upper (hE.early m)
    (congrFun (congrFun (congrFun (congrFun hE.classes m) k) (o+x.val)) d)
    hK hfull hh hm hd hk hmain ho hx Iff.rfl rfl rfl hsmall hroom

#print axioms monitor_regular_iff
#print axioms canonical_witness

open StageLaw (Frame Tables History)
open Erdos1183.CubicLabel.Supply (modulus horizon)
variable [LinearOrder V] {I β : Type} {p : ℝ → V → β} {C C₀ Z ρ : ℝ}
    {P : Frame V I} {A : Tables V I} {w : History ℕ V} {b : Bool}
    {D : MonitorLists.Requests p m C} {jobs : ℕ → Finset (MonitorExp.Late.Need V)}
    {fallback : ℕ → ℝ}

/-- Bound the actual factors, using only the request membership rule
for a witnessed word, the fulfilled requests and the realized raw
late tests. At shorter lengths the monitor fields are vacuous. -/
theorem actual_monitored {hρ : 0 < ρ} {regular : Fin d → Prop}
    (hE : MarkerReal.Compatible G M N E) (hK : K.slow = E.slow)
    (hfull : MonitorMerge.Complete E)
    (hh : Matches G M F q r N o m E.ratio
      (Incidence.canonical G M F N o m d k E.c ρ hρ regular (supplyAt E J o m d k)))
    (hm : E.M ≤ m) (hd : ForcedWord.AtScale m d) (hk : 2 ≤ k)
    (ho : ∀ i < d, E.c.ordinary m (o+i) d k)
    (sc : Incidence.Scale E.c.lower C₀ m) (hC : 0 ≤ C₀) (hU : E.c.U m ≤ 2*m)
    (hZ : 2 ≤ Z)
    (ht : ∀ j, 2^j ≤ m → j ∈ (P.fill A).program.stages)
    (hq : K.Q = modulus) (hi : Index P K)
    (hf : ∀ n, n < E.N → P.first n = J (K.slow n))
    (hl : ∀ x a, (Incidence.canonical G M F N o m d k E.c ρ hρ regular
        (supplyAt E J o m d k)).Witness o m x J E.word (E.fullFamily K hK) a
        (fun i z => MarkerReal.B M E.c i z.val) →
      ((E.word (E.base a)).omitted.card:ℝ) ≤ Z*(m:ℝ)^(0.25:ℝ) →
      (Incidence.canonical G M F N o m d k E.c ρ hρ regular
        (supplyAt E J o m d k)).Listed o m x b (LabelPrefix.aligned E K hK)
          E.exceptional J (fun i z => MarkerReal.B M E.c i z.val) fallback D jobs Z a)
    (hclear : (P.fill A).program.Clear m (StageLaw.rectangle o d k) w)
    (hy : E.c.Main m k → ∀ j < horizon m, D.holds j (P.trace E.N A w))
    (hraw : E.c.Main m k → RawAt E.N m (StageRaw.lateStage m) jobs P A w) :
    (Incidence.canonical G M F N o m d k E.c ρ hρ regular (supplyAt E J o m d k)).Monitored
      (P.fill A).program.stages (WindowMoment.Schedule.actual o P A w b ρ) := by
  have hs : (Incidence.canonical G M F N o m d k E.c ρ hρ regular
      (supplyAt E J o m d k)).Scales m (weight d) :=
    Incidence.canonical_scales G M F N o m d k E.c ρ hρ regular (supplyAt E J o m d k)
  refine hs.monitored (U := LabelPrefix.aligned E K hK) (R := E.exceptional)
    (B := fun i z => MarkerReal.B M E.c i z.val) (fallback := fallback) (E := Z)
    (D := D) (jobs := jobs) (s := b) hd.pos (Scales.room_of_incidence sc) ht
    hq hi hf ?_ hclear hy hraw
  intro hmain x hx
  obtain ⟨a, hw, he⟩ := canonical_witness (x := x) hE hK hfull hh hm hd hk
    hmain (ho x.val x.isLt) hx (Incidence.early_bound M hU) (sc.few hC)
  exact ⟨a, hl x a hw (he.trans (mul_le_mul_of_nonneg_right hZ (by positivity)))⟩

#print axioms actual_monitored
end Schedule
end WindowMoment
