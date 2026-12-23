import MonitorMergeSegment
import LabelPrefixBase

/-!
# Segment rows for the realized alphabet

Every position of a selected side is also a position of the original
ordinary word. Its introduction block is therefore fixed by agreement
on the retained high coordinates. The same retained labels witness
injectivity on regular progressions inside the interval.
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

theorem side_block (hu : StageRaw.Nested E.upper)
    (H : LabelPrefix.Meaning K E.upper S M) (ret : RealizedLabels.Retained E.c S M)
    {m : ℕ} (i : ℕ) (a : E.Y) (he : a.val.m = m)
    (u : ℕ) (hu' : u < a.val.len) (v : ℕ) (hv' : v < a.val.len) :
    R.p (2 * (m:ℝ) ^ (1.001:ℝ)) (K.site i (a.val.start + u*a.val.d)) =
      R.p (2 * (m:ℝ) ^ (1.001:ℝ)) (K.site i (a.val.start + v*a.val.d)) := by
  subst m
  have ha := E.side_ok a
  have h := ha.inside
  have hz : a.val.off+u < a.val.k := by omega
  have ht : a.val.off+v < a.val.k := by omega
  rw [a.val.pos_shift u,a.val.pos_shift v]
  apply R.same (pullback hu K.forget) (le_refl _)
  simp only [K.drop]
  refine (H.high _ _ _ (ha.valid.fits _ hz) (ha.valid.fits _ ht)).mpr ?_
  exact ret.high_of_agree (RealizedLabels.ordinary_agree ha.valid.ordinary hz ht
    (intro_strict ha.valid.step.pos))

omit [DecidableEq L] [LinearOrder V] in
theorem regular_high (H : LabelPrefix.Meaning K E.upper S M)
    (he : K.slow = E.slow) {m x d k : ℕ} (hf : ForcedWord.Inside E.N x d k)
    (hr : regular E m x d k) :
    Function.Injective (fun i : Fin k => RealizedLabels.high S M
      ((m:ℝ)/E.ratio) (x+i.val*d)) := by
  intro i t eq
  have hu := (H.high ((m:ℝ)/E.ratio) _ _ (hf _ i.isLt) (hf _ t.isLt)).mpr eq
  rw [he] at hu
  exact Fin.ext (MarkerReal.distinct_of_not_coincides hr (mem_range.mpr i.isLt)
    (mem_range.mpr t.isLt) hu)

#print axioms side_block
#print axioms regular_high
end MonitorMerge