import MonitorMergeFull
import MonitorMergeCatalog
import MonitorMergeBalance
import LabelPrefixActual

/-!
# The catalog of monitored progressions

Represent an ordinary progression by its complete record when it
has no fine repetition. Otherwise use a longest internal interval.
An interval containing sufficiently many heavy letters needs no light
rows. Every other selected interval is represented in the same
experiment that supplied the marker assignment.
-/

set_option autoImplicit false
open Finset MarkerReal StageLaw MonitorLists
open LocalDeletion.Marker.Data (Assignment Segments Constants balance bits)
open ForcedWord (δ)
open scoped Classical
noncomputable section

namespace MonitorMerge

variable {L V : Type} [DecidableEq L] (E : Experiment L)

/-- Every selected light side, including all repeated uses of a slow record. -/
def SideRows (Z : Program V) (w : History ℕ V) : Prop :=
  ∀ a : E.Y, Z.Monitored w a.val.m a.val.start a.val.d (E.lightAt a)

theorem catalog (hE : Complete E) (hM : E.M ≤ E.c.start)
    (hstart : 2 ≤ E.c.lower * E.c.start) {Z : Program V} {w : History ℕ V}
    (hfull : FullRows E Z w) (hside : SideRows E Z w) :
    Z.Catalog E.c E.N E.slow (regular E) w := by
  intro m x d k hm hd hfit ho hk htest
  have h₂ : 2 ≤ k := by
    have h : (2:ℝ) ≤ k := hstart.trans
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) E.c.lower_pos.le).trans hk.1)
    exact_mod_cast h
  rcases classify E hE (hM.trans hm) h₂ hk hd hfit ho with ha|⟨i,v,hv,hl,hi,hlight⟩
  · left
    let a : E.X := ⟨⟨m,x,d,k,0,k⟩,ha⟩
    apply hfull a
    rcases htest with ht|ht
    · exact Or.inl ht
    · right
      exact (E.repeatedAt_base a ((m:ℝ)/E.ratio)).mpr (not_not.mp ht)
  · exact Or.inr ⟨i,v,hv,hl,hi,fun h => hside ⟨⟨m,x,d,k,i,v⟩,hlight h⟩⟩

variable [LinearOrder V] (K : LabelPrefix.Keys L V E.N) (hK : K.slow = E.slow)
  (f : ∀ d, ↥(E.piece d).keep → Fin (E.piece d).M)

def lightFamily (i m : ℕ) (eligible : V → Prop) :=
  Lifted.family ((LabelPrefix.layout E K hK).lift i) f eligible m

/-- Premises for a single stage and scale. The block equality
comes from the common future of the original progressions. -/
theorem light_bounds {β : Type} {p : ℝ → V → β}
    {c : Constants} {i m : ℕ} {C B A : ℝ} (eligible : V → Prop)
    (hs : Segments E.piece c E.M)
    (hm : 1 ≤ (m:ℝ)) (hi : i ≤ balance m) (hb : 0 ≤ B)
    (hpath : ∑ l ∈ Icc 1 i, Real.logb 2 (K.Q l) ≤ B * (2:ℝ)^i)
    (hcost : c.K + 1 / Real.log 2 + 6*B ≤ C) (hcost' : A + 1 / Real.log 2 ≤ C)
    (h4 : ∀ T : Finset V, T.card = 4 →
      ((LabelPrefix.Layout.extended (F := E.cutFamily K hK) (S := E.piece) i m T).card : ℝ) ≤
        bits (A * (m:ℝ) ^ (0.30:ℝ)))
    (hblock : ∀ a : E.Y, a.val.m = m → ∀ u < a.val.len, ∀ v < a.val.len,
      p (2 * (m:ℝ) ^ (1.001:ℝ)) (K.site i (a.val.start + u*a.val.d)) =
        p (2 * (m:ℝ) ^ (1.001:ℝ)) (K.site i (a.val.start + v*a.val.d))) :
    (lightFamily E K hK f i m eligible).Bounds p m C := by
  refine Lifted.of_records (LabelPrefix.layout E K hK) f eligible hs hm hi hb
    hpath hcost hcost' h4 ?_ hblock
  intro d hd
  obtain ⟨a,rfl⟩ := E.get_cut d
  have h := (E.side_ok a).inside
  have hk := (E.side_ok a).valid.short
  change a.val.m = m at hd
  change a.val.len ≤ m
  omega

theorem side_rows {c : Constants} {J : L → ℕ} {B : ℕ → E.H → ℝ} {β : ℝ}
    (hs : Segments E.piece c E.M) (h : Assignment E.word E.piece B β J f)
    (hβ : β ≤ δ) (Z : Program V) (w : History ℕ V)
    (hfirst : ∀ n < E.N, Z.first n = J (E.slow n))
    (eligible : ℕ → V → Prop) (hx : ∀ i, Z.index i = K.site i)
    (hel : ∀ i, ∀ n < E.N, Z.active i (before Z.base i w) n ↔ eligible i (K.site i n))
    (ht : ∀ a : E.Y, ∀ i ∈ Z.through a.val.m,
      PassAll ((lightFamily E K hK f i a.val.m (eligible i)).light i a.val.m)
        (sample (Z.decision i (before Z.base i w)) (w i)))
    {l C : ℝ} (hl : l ≤ c.b*c.c) (hmargin : ∀ m ≥ E.M, Balance.Margin l C m) :
    SideRows E Z w := by
  intro a
  have hm := (E.side_ok a).valid.large
  have hfirst' : ∀ n < E.N, Z.first n = J (K.slow n) := by rw [hK]; exact hfirst
  have hv := Lifted.monitor_of_segments (LabelPrefix.layout E K hK) hs h hβ Z w hfirst'
    eligible (m := a.val.m) (fun i _ => hx i) (fun i _ => hel i) (ht a) a rfl
    (E.side_ok a).valid.step.pos hl (hmargin _ hm)
  change Z.Monitored w a.val.m a.val.start a.val.d
    (ForcedWord.light K.slow a.val.m a.val.start a.val.d a.val.len) at hv
  rw [hK] at hv
  exact hv

#print axioms catalog
#print axioms light_bounds
#print axioms side_rows
end MonitorMerge
end

/-!
# Light rows before and after the balance cutoff

A surviving stage through the cutoff has scale at most the word
scale, hence all rows used by the balance proof are present. Beyond
that cutoff the empty family suffices. The predicate is monotone in
the available set of tests, so additional tests can share a stage.
-/

set_option autoImplicit false
open Finset MarkerReal MonitorLists StageLaw
open LocalDeletion.Marker.Data (Assignment Segments Constants balance bits)
open ForcedWord (δ)
open scoped Classical
noncomputable section

namespace MonitorMerge

theorem dyadic_le {m i : ℕ} (hm : 0 < m) (hi : i ≤ balance m) : 2^i ≤ m := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have h' : (2:ℝ)^i ≤ (m:ℝ) := (Lifted.phase_bound h hi).trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (0.90:ℝ) ≤ 1))
  exact_mod_cast h'

variable {L V : Type} [DecidableEq L] [LinearOrder V]
  (E : Experiment L) (K : LabelPrefix.Keys L V E.N) (hK : K.slow = E.slow)
  (f : ∀ d, ↥(E.piece d).keep → Fin (E.piece d).M)

def segment (i m : ℕ) (e : V → Prop) (T : Finset (Test V)) : Prop :=
  i ≤ balance m → (lightFamily E K hK f i m e).light i m ⊆ T

theorem segment_choice {β : Type} {p : ℝ → V → β} {c : Constants}
    {C B A : ℝ} (scales : Finset ℕ)
    (hs : Segments E.piece c E.M) (hb : 0 ≤ B)
    (hpath : ∀ i, ∑ l ∈ Icc 1 i, Real.logb 2 (K.Q l) ≤ B * (2:ℝ)^i)
    (hcost : c.K + 1 / Real.log 2 + 6*B ≤ C) (hcost' : A + 1 / Real.log 2 ≤ C)
    (h4 : ∀ m ∈ scales, ∀ i ≤ balance m, ∀ T : Finset V, T.card = 4 →
      ((LabelPrefix.Layout.extended (F := E.cutFamily K hK) (S := E.piece) i m T).card : ℝ) ≤
        bits (A * (m:ℝ) ^ (0.30:ℝ)))
    (hblock : ∀ m ∈ scales, ∀ i ≤ balance m, ∀ a : E.Y, a.val.m = m →
      ∀ u < a.val.len, ∀ v < a.val.len,
      p (2 * (m:ℝ) ^ (1.001:ℝ)) (K.site i (a.val.start + u*a.val.d)) =
        p (2 * (m:ℝ) ^ (1.001:ℝ)) (K.site i (a.val.start + v*a.val.d))) :
    ∀ m ∈ scales, ∀ i : ℕ, 2^i ≤ m → ∀ e : V → Prop,
      ∃ (α : Type) (F : LightFamily α V), F.Bounds p m C ∧ segment E K hK f i m e (F.light i m) := by
  intro m hm i hi e
  by_cases h : i ≤ balance m
  · have hm' : (1:ℝ) ≤ m := by
      have hp : 0 < m := lt_of_lt_of_le (by positivity) hi
      exact_mod_cast (show 1 ≤ m from hp)
    exact ⟨_,lightFamily E K hK f i m e,
      light_bounds E K hK f e hs hm' h hb (hpath i) hcost hcost'
        (h4 m hm i h) (hblock m hm i h),fun _ => Subset.rfl⟩
  · let F : LightFamily Unit V := ⟨∅,fun _ => ∅⟩
    refine ⟨_,F,?_,fun he => (h he).elim⟩
    constructor
    · simp [F]
    · simp [F]
    · intro v
      simp only [F,filter_empty,card_empty,Nat.cast_zero]
      positivity
    · intro T _
      simp only [F,filter_empty,card_empty,Nat.cast_zero]
      positivity

theorem side_rows_of_segment {c : Constants} {J : L → ℕ} {B : ℕ → E.H → ℝ} {β : ℝ}
    (hs : Segments E.piece c E.M) (h : Assignment E.word E.piece B β J f)
    (hβ : β ≤ δ) (Z : Program V) (w : History ℕ V)
    (hfirst : ∀ n < E.N, Z.first n = J (E.slow n))
    (eligible : ℕ → V → Prop) (hx : ∀ i, Z.index i = K.site i)
    (hel : ∀ i, ∀ n < E.N, Z.active i (before Z.base i w) n ↔ eligible i (K.site i n))
    (scales : Finset ℕ) (T : ℕ → ℕ → Finset (Test V))
    (hme : ∀ a : E.Y, a.val.m ∈ scales)
    (ht : ∀ m ∈ scales, ∀ i : ℕ, 2^i ≤ m → segment E K hK f i m (eligible i) (T i m))
    (hp : ∀ m ∈ scales, ∀ i : ℕ, 2^i ≤ m → PassAll (T i m)
      (sample (Z.decision i (before Z.base i w)) (w i)))
    {l C : ℝ} (hl : l ≤ c.b*c.c) (hmargin : ∀ m ≥ E.M, Balance.Margin l C m) :
    SideRows E Z w := by
  refine side_rows E K hK f hs h hβ Z w hfirst eligible hx hel ?_ hl hmargin
  intro a i hi r hr
  have hj : i ≤ balance a.val.m := (mem_filter.mp hi).2
  have hm := dyadic_le (E.side_ok a).valid.step.pos hj
  exact hp _ (hme a) i hm r (ht _ (hme a) i hm hj hr)

#print axioms segment_choice
#print axioms side_rows_of_segment
end MonitorMerge