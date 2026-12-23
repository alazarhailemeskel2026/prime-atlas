import WindowMomentRequests
import LabelPrefixActual
import MonitorMergeCatalog
import IncidenceCanonical

/-!
# Realizing the regular starts in the common interval experiment

A main regular start has no repetition at the finer marker scale.
Completeness therefore supplies its ordered progression as a full
record. The matrix label of that record is the code at this same
start. Its omitted sites are identified with the position mask using
the injectivity of the slow letters. The column count gives both a
nonempty allowed set and the uniform omission bound for the late
tests. These records can be used without any further choice of signs.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule

open MarkerReal RealizedLabels LabelPrefix LocalDeletion.Marker.Data

/-- The marker supply of the full word. Validity of the run is not
needed to define the flag. Only its values at regular main starts
are used by the schedule. -/
def supplyAt {L : Type} [DecidableEq L] (E : Experiment L) (J : L → ℕ)
    (o m d k : ℕ) (x : Fin d) : Prop :=
  ¬ LocalDeletion.Marker.Data.poor J m (E.full ⟨m,o+x.val,d,k,0,k⟩).sites

variable {σ γ V Λ Q : Type} [Fintype σ]
    {G : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}
    {d k m N o : ℕ} {E : Experiment (Sites N (slow G M))}
    {F : GeoLabel.Aux (Slow G M)} {S : Schedule Λ Q d k}
    {q r : ℕ → ℕ}

/-- The recorded regularity test agrees with injectivity of the high
letters on the original progression. -/
theorem regular_of_projections
    (hslow : E.slow = RealizedLabels.site N (slow G M)) (hupp : E.upper = RealizedLabels.upper G M)
    (hf : ForcedWord.Inside N o d k) :
    MonitorMerge.regular E m o d k ↔ Function.Injective (fun i : Fin k =>
      high G M ((m:ℝ)/E.ratio) (o+i.val*d)) := by
  let u := (m:ℝ)/E.ratio
  let f : ℕ → Set (Sites N (slow G M)) := fun i => E.upper u (E.slow (o+i*d))
  have he (i j : Fin k) : f i.val = f j.val ↔
      high G M u (o+i.val*d) = high G M u (o+j.val*d) := by
    unfold f
    rw [hupp, hslow]
    exact RealizedLabels.upper_eq G M _ (hf _ i.isLt) (hf _ j.isLt)
  change (¬ Coincides f k) ↔ _
  constructor
  · intro h i j hij
    exact Fin.ext (distinct_of_not_coincides h (mem_range.mpr i.isLt)
      (mem_range.mpr j.isLt) ((he i j).mpr hij))
  · rintro h ⟨i,j,hij,hj,hij'⟩
    have h' : (⟨i,hij.trans hj⟩ : Fin k) = ⟨j,hj⟩ :=
      h ((he ⟨i,hij.trans hj⟩ ⟨j,hj⟩).mp hij')
    exact hij.ne (congrArg Fin.val h')

variable [DecidableEq (Sites N (slow G M))]
    {K : Keys (Sites N (slow G M)) V E.N}
    {J : Sites N (slow G M) → ℕ} {x : Fin d}

/- The regularity check at the coarser projection also rules out a
repeat in every finer projection, including the segment cutoff. -/
omit [DecidableEq (Sites N (slow G M))] in
theorem no_repeat_below
    (hslow : E.slow = RealizedLabels.site N (slow G M)) (hupp : E.upper = RealizedLabels.upper G M)
    (hh : Matches G M F q r N o m E.ratio S) (hx : S.regular x)
    {u : ℝ} (hu : u ≤ (m:ℝ)/E.ratio) :
    ¬ E.same ⟨m,o+x.val,d,k,0,k⟩ u := by
  rintro ⟨i,j,hij,hj,he⟩
  change E.upper u (E.slow (o+x.val+i*d)) = E.upper u (E.slow (o+x.val+j*d)) at he
  rw [hupp,hslow] at he
  have ht : (⟨i,hij.trans hj⟩ : Fin k) = ⟨j,hj⟩ :=
    hh.regular x hx (RealizedLabels.upper_mono G M hu he)
  exact hij.ne (congrArg Fin.val ht)

/-- Only the realized early indices and class at this scale are needed
to identify the mask of the selected word. -/
theorem witnessed (hN : E.N = N)
    (hslow : E.slow = RealizedLabels.site N (slow G M)) (hupp : E.upper = RealizedLabels.upper G M)
    (hearly : E.early m = M.early (E.c.U m))
    (hc : E.classes m k (o+x.val) d = Incidence.classAt M E.c m k o x)
    (hK : K.slow = E.slow)
    (hfull : MonitorMerge.Complete E) (hh : Matches G M F q r N o m E.ratio S)
    (hm : E.M ≤ m) (hd : ForcedWord.AtScale m d) (hk : 2 ≤ k)
    (hmain : E.c.Main m k) (ho : E.c.ordinary m (o+x.val) d k)
    (hx : S.regular x)
    (hs : S.supply x ↔ supplyAt E J o m d k x)
    (hb : S.B x = MarkerReal.B M E.c m (Incidence.classAt M E.c m k o x))
    (homit : S.omitted x = Incidence.omittedAt M E.c m k (Incidence.classAt M E.c m k o x))
    (hsmall : ((M.early (E.c.U m)).card:ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ))
    (hroom : 2*(m:ℝ)^(0.25:ℝ) < E.c.lower*m) :
    ∃ a : E.X, S.Witness o m x J E.word (E.fullFamily K hK) a
      (fun i z => MarkerReal.B M E.c i z.val) ∧
      ((E.word (E.base a)).omitted.card:ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ) := by
  let run : Run := ⟨m,o+x.val,d,k,0,k⟩
  have hv : run.Valid E.c E.N E.M := by
    refine ⟨hm,hk,hmain,hd,?_,ho⟩
    rw [hN]
    exact fun z hz => RealizedLabels.position_lt hh.fit x ⟨z,hz⟩
  have hn : ¬ E.repeated run :=
    no_repeat_below hslow hupp hh hx hh.low
  let a : E.X := ⟨run,mem_filter.mpr ⟨hfull run hv (Nat.zero_add k).le,hv,hn⟩⟩
  have hcode : (E.base a).val.code = Incidence.classAt M E.c m k o x := hc
  have he : ((E.word (E.base a)).omitted.card:ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ) := by
    refine (Nat.cast_le.mpr (LabelPrefix.recorded_omissions E (E.base a))).trans ?_
    change ((E.early m).card:ℝ) ≤ _
    rw [hearly]
    exact hsmall
  have hfew : (E.word (E.base a)).omitted.card < k :=
    Nat.cast_lt.mp (he.trans_lt (hroom.trans_le hmain.1))
  refine ⟨a, ⟨rfl, rfl, rfl, rfl, ?_, ?_, hs, ?_, hfew⟩, he⟩
  · intro h
    exact no_repeat_below (u := (m:ℝ)/E.ratio) hslow hupp hh hx le_rfl
      ((E.repeatedAt_base a _).mp h)
  · change S.B x = MarkerReal.B M E.c m (E.base a).val.code
    rw [hcode, hb]
  · intro l
    change l ∉ S.omitted x ↔ (E.base a).val.letter l.val ∈ (E.word (E.base a)).anchors
    rw [← LabelPrefix.in_anchors E (E.base a) l.val l.isLt]
    change l ∉ S.omitted x ↔ l.val ∉ E.omitted m k (E.base a).val.code
    rw [hcode, homit]
    simp only [Experiment.omitted, Incidence.omittedAt, hearly, mem_filter,
      mem_univ, mem_range, l.isLt, true_and]

#print axioms regular_of_projections
#print axioms no_repeat_below
#print axioms witnessed
end Schedule
end WindowMoment
