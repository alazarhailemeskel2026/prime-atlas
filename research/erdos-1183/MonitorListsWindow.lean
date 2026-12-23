import MonitorListsRoom
import MonitorListsListed
import MonitorListsResults
import WindowMomentActual

/-!
# The window certificate on a realized history

Both orientations are read from the same complete program. The
canonical test for a start is linked first to its slow word and
then to the actual main and late requests for that word.
-/

set_option autoImplicit false
open Finset RealizedLabels GeoLabel ForcedWord MonitorExp StageLaw
open Erdos1183.CubicLabel.Supply (horizon horizon_size)
open WindowMoment.Schedule (supplyAt)
open scoped Classical
noncomputable section
namespace MonitorLists

variable {ε A C H : ℝ} {D : Dimensions ε}
  {σ γ : Type} [Fintype σ] {c : Config} {N j j₀ m d k x : ℕ}
  {S : Schedule} {M : Table σ γ} {F : Aux (Slow S M)}
  [LinearOrder (Prefix S M N)] {R : LabelTree.Realization (Levels S M N)}
  {v : Marked D j S M c N} {u : Spec D A}
  {T : Outline.Charts R (ℕ × Finset (Prefix S M N)) (4*C) c.start}
  {w : History ℕ (Prefix S M N)}

theorem window (L : RowDesign u v R C H)
    (hc : LabelTree.Cutoff (4*C) (Late.K C) H c.start j₀) (hH : 2 ≤ H)
    (ha : v.outline.Built (Late.K C) H (StagePlan.recipe v.outline N L.stage) T)
    (hw : v.outline.Admitted T w)
    (step : WindowAt c N x m d k) (hs : Incidence.Scale c.lower C m)
    (hu : c.U m ≤ 2*m) (ht : threshold m ≤ (m:ℝ)/ratio)
    (hclear : (v.outline.program T).Clear m (rectangle x d k) w) (b : Bool) :
    (tests S M F u c N x m d k
      (supplyAt (records S M c N) v.first x m d k)).Monitored
      (v.outline.program T).stages
      (fun i l j => factor (1-2*adjusted u.p u.q) b
        ((v.outline.program T).read j (x+i.val+l.val*d) w)) := by
  let E := records S M c N
  let P := v.outline.frame R (ℕ × Finset (Prefix S M N)) (4*C) c.start
  let fallback := LocalDeletion.Marker.Data.repeatCost (parameters D j) ratio
  let jobs := (catalogue E (keys S M N) (keys_slow S M c N) v.first (charge S M c N)
    fallback (adjusted u.p u.q)).jobs R.p C H
  have hm : m ∈ L.stage.scales := mem_Ico.mpr ⟨step.start,step.scale_lt⟩
  have hl : 2^250 ≤ m := hc.late.large.trans step.start
  have hin (i : ℕ) (hi : 2^i ≤ m) : i ∈ (v.outline.program T).stages := by
    apply mem_range.mpr
    have h := v.covered step.scale_lt.le
    apply Nat.lt_succ_of_lt
    exact lt_of_not_ge fun he => h.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hi)
  have hh := tests_match S M F u step ht (supplyAt E v.first x m d k)
  refine WindowMoment.Schedule.actual_monitored
    (E := E) (K := keys S M N) (J := v.first) (P := P) (A := T) (w := w)
    (fallback := fallback) (D := L.stage.requests m) (jobs := jobs) (b := b)
    (MarkerReal.actual_compatible S M c N c.start ratio (MonitorMerge.box N))
    (keys_slow S M c N) (records_complete S M c N) hh
    step.start step.step ((by decide : 2 ≤ 3).trans step.three) step.ordinary
    hs (zero_le_one.trans L.large) hu hH hin rfl (fun _ _ _ => rfl)
    (fun _ _ => rfl) ?_ hclear ?_ ?_
  · intro i a hwit ho
    have hk : k ≤ m := by
      have h₁ : a.val.k = k := hwit.len
      have h₂ : a.val.m = m := hwit.scale
      exact (h₁.symm.trans_le (E.word_ok a).1.short).trans_eq h₂
    exact listed L.valid hwit ho rfl hk (le_refl _) hl hm b
  · intro _ i hi
    have hpow : 2 ^ horizon m ≤ m := by exact_mod_cast (horizon_size step.step.pos).1
    exact StagePlan.on_trace ha hw hm (hin _ ((Nat.pow_le_pow_right
      (by decide : 0 < 2) hi.le).trans hpow))
  · intro _
    exact StagePlan.on_late ha hc hw hm (hin _ (StageRaw.late_stage_bounds hl).2.1) rfl rfl

#print axioms window
end MonitorLists
