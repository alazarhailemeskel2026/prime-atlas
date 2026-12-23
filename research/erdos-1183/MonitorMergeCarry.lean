import MonitorMergeFull
import LabelPrefixActual
import MonitorMergeLift
import StageLawCharged
import MonitorExpPrepare

/-!
# Selection of the complete word class

The repeated class pays the coarser incidence bound and retains every
position. Regular words use their actual matrix and omit precisely the
announced coordinates. The supplied and poor alternatives partition
these regular words. The balance margin guarantees a nonempty anchor.
-/

set_option autoImplicit false
open Finset MarkerReal StageLaw LocalDeletion.Marker.Data
open scoped Classical
noncomputable section

namespace MonitorMerge
variable {L V : Type} [DecidableEq L] (E : Experiment L)
  (K : LabelPrefix.Keys L V E.N) (hK : K.slow = E.slow)
  (J : L → ℕ) {B : ℕ → E.H → ℝ} {c : Constants}

theorem full_tier {l C : ℝ} (a : E.X)
    (ha : E.c.α*a.val.m/4 ≤ a.val.k ∨ E.exceptional (E.base a))
    (hl : l ≤ E.c.lower) (hC : 0 ≤ C) (hm : Balance.Margin l C a.val.m)
    (hO : ((E.early a.val.m).card:ℝ) ≤ 2 * (a.val.m:ℝ)^(0.25:ℝ))
    (hB : ∀ d, B a.val.m d ≤ E.c.α*a.val.m/80)
    (hR : repeatCost c E.ratio a.val.m ≤ E.c.lower*a.val.m/20) :
    ∃ (t : Tier E.H) (O : Finset ℕ),
      (LabelPrefix.block E K hK J a.val.m a.val.k t).select (E.base a) ∧
      exponent B (repeatCost c E.ratio) a.val.m t ≤ (a.val.k:ℝ)/20 ∧
      O.card ≤ 2 * (a.val.m:ℝ)^(0.25:ℝ) ∧
      ∀ i < a.val.k, i ∉ O ↔ (E.base a).val.letter i ∈
        (LabelPrefix.block E K hK J a.val.m a.val.k t).allowed (E.base a) := by
  let w := E.base a
  have hv := (E.word_ok a).1
  have hk := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans hv.main.1
  have hp : 0 < a.val.k := lt_of_lt_of_le (by decide : 0 < 2) hv.length
  have ho : (E.word w).omitted.card < a.val.k :=
    lt_of_le_of_lt (LabelPrefix.recorded_omissions E w) (omissions_lt hm hk hp hC hO)
  have activate (t : Tier E.H)
      (ht : LabelPrefix.Aligned.applyTier (A := E.word) E.exceptional J a.val.m w t) :
      (LabelPrefix.block E K hK J a.val.m a.val.k t).select w :=
    (LabelPrefix.aligned E K hK).active E.exceptional J a.val.m a.val.k t rfl rfl ht ho
  by_cases hr : E.exceptional w
  · refine ⟨.repeated,∅,activate .repeated hr,?_,?_,?_⟩
    · exact hR.trans (div_le_div_of_nonneg_right hv.main.1 (by norm_num))
    · rw [card_empty,Nat.cast_zero]
      positivity
    · intro i hi
      exact iff_of_true (notMem_empty _) (mem_image_of_mem w.val.letter (mem_range.mpr hi))
  have ht : E.c.α*a.val.m/4 ≤ a.val.k := ha.resolve_right hr
  have hu : B a.val.m (E.matrix w) ≤ (a.val.k:ℝ)/20 := by
    linarith only [ht,hB (E.matrix w)]
  let O := E.omitted w.val.scale w.val.len w.val.code
  have hs : (O.card:ℝ) ≤ 2 * (a.val.m:ℝ)^(0.25:ℝ) :=
    (Nat.cast_le.mpr (E.omitted_card w.val.scale w.val.len w.val.code)).trans hO
  by_cases hb : poor J a.val.m (E.word w).line.sites
  · refine ⟨.poor (E.matrix w),O,activate (.poor (E.matrix w)) ⟨hr,rfl,hb⟩,?_,hs,
      LabelPrefix.in_anchors E w⟩
    exact (sub_le_self _ (by positivity : (0:ℝ) ≤ (a.val.m:ℝ)^(997/1000:ℝ))).trans hu
  · exact ⟨.supplied (E.matrix w),O,activate (.supplied (E.matrix w)) ⟨hr,rfl,hb⟩,hu,hs,
      LabelPrefix.in_anchors E w⟩

#print axioms full_tier
end MonitorMerge
end

/-!
# From normalized complete-word charges to cumulative bounds

Use the final charge at the balance cutoff of the selected class.
The divisor correction is bounded by the volume of the same prefix.
For each concrete word this proves both cumulative product estimates
with a common class and omission mask.
-/

set_option autoImplicit false
open Finset MarkerReal StageLaw LocalDeletion.Marker.Data
open MonitorLists (Charged factor)
open MonitorExp.Late (Volume penalty_le)
open scoped Classical
noncomputable section

namespace MonitorMerge

variable {L V : Type} [DecidableEq L] (E : Experiment L)
  (K : LabelPrefix.Keys L V E.N) (hK : K.slow = E.slow)
  (J : L → ℕ) (B : ℕ → E.H → ℝ) (c : Constants)

def FullCharges (tr : ℕ → V → Option Bool) : Prop :=
  ∀ a : E.X, E.c.α*a.val.m/4 ≤ a.val.k ∨ E.exceptional (E.base a) →
    ∀ t, (LabelPrefix.block E K hK J a.val.m a.val.k t).select (E.base a) → ∀ b,
      Charged (LabelPrefix.block E K hK J a.val.m a.val.k t)
        (exponent B (repeatCost c E.ratio) a.val.m t) a.val.m (balance a.val.m)
        (fun j v => factor (1/2) b (tr j v))

structure FullRoom (l C : ℝ) : Prop where
  large : 3080 ≤ C
  volume : Volume K
  lower : l ≤ E.c.lower
  margin : ∀ m ≥ E.M, Balance.Margin l C m
  early : ∀ m ≥ E.M, ((E.early m).card:ℝ) ≤ 2 * (m:ℝ)^(0.25:ℝ)
  regular : ∀ m ≥ E.M, ∀ d, B m d ≤ E.c.α*m/80
  repeated : ∀ m ≥ E.M, repeatCost c E.ratio m ≤ E.c.lower*m/20

theorem full_caps (Z : Program V) (w : History ℕ V)
    (tr : ℕ → V → Option Bool)
    (htr : ∀ j n, n < E.N → tr j (K.site j n) = Z.read j n w)
    (ht : ∀ a : E.X, ∀ i ≤ balance a.val.m, i ∈ Z.stages)
    {l C : ℝ} (hr : FullRoom E K B c l C)
    (hd : FullCharges E K hK J B c tr) : FullCaps E Z w C := by
  intro a ha
  have hm := (E.word_ok a).1.large
  have hp : (1:ℝ) ≤ a.val.m := by
    exact_mod_cast (show 1 ≤ a.val.m from (E.word_ok a).1.step.pos)
  have hC : 0 ≤ C := le_trans (by norm_num) hr.large
  obtain ⟨t,O,hsel,hcost,hsize,hmask⟩ :=
    full_tier E K hK J a ha hr.lower hC (hr.margin _ hm) (hr.early _ hm)
      (hr.regular _ hm) (hr.repeated _ hm)
  let F := E.fullFamily K hK
  let d := F.read (balance a.val.m) a
  have hpen : F.D d ≤ C * (a.val.m:ℝ)^(0.90:ℝ) :=
    (penalty_le (F := F) hr.volume hr.large d).trans
      (mul_le_mul_of_nonneg_left (Lifted.phase_bound hp le_rfl) hC)
  refine ⟨O,_,_,hcost,hpen,hsize,?_⟩
  intro b
  exact Z.charged_cap (a := a) (F := F) (G := LabelPrefix.block E K hK J a.val.m a.val.k t)
    O hmask (E.full_distinct K hK) hsel (ht a) htr (hd a ha t hsel b)

#print axioms full_caps
end MonitorMerge