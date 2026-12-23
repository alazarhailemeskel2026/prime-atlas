import MarkerRealLate
import MonitorMergeCarry
import MonitorMergeSegment
import MonitorListsProgram

/-!
# Recovering the balance catalog from an admitted history

A requested full-word charge runs up to the logarithmic horizon.
The balance stage lies within that horizon. The light rows are read
from the block selected on the actual incoming history. Coherence of
the keys lets both arguments use the same trace.
-/

set_option autoImplicit false
open Finset MarkerReal StageLaw MonitorLists
open LocalDeletion.Marker.Data (Constants Conclusion Segments Tier balance exponent repeatCost)
open ForcedWord (δ)
open scoped Classical
noncomputable section
namespace MonitorMerge

variable {L V : Type} [DecidableEq L] [LinearOrder V] (E : Experiment L)
  (K : LabelPrefix.Keys L V E.N) (hK : K.slow = E.slow)
  (J : L → ℕ) (B : ℕ → E.H → ℝ) (c : Constants)

def FullRequests (U : ℕ → Finset (Demand V)) : Prop :=
  ∀ a : E.X, E.c.α*a.val.m/4 ≤ a.val.k ∨ E.exceptional (E.base a) →
    ∀ t : Tier E.H, (LabelPrefix.block E K hK J a.val.m a.val.k t).select (E.base a) →
    ∀ b, Demand.records (LabelPrefix.block E K hK J a.val.m a.val.k t)
      (exponent B (repeatCost c E.ratio) a.val.m t) (1/2) b a.val.m
      (Nat.log 2 a.val.m) ∈ U a.val.m

omit [DecidableEq L] [LinearOrder V] in
theorem frame_coherent {W : Type} (D : Frame V W)
    (hx : ∀ i, D.index i = K.site i)
    (hfirst : ∀ n < E.N, D.first n = J (E.slow n))
    (he : K.slow = E.slow) : D.Coherent E.N := by
  constructor
  · intro j n hn m hm h
    rw [hx] at h
    rw [hfirst _ hn,hfirst _ hm,← he]
    exact K.first_eq J h
  · intro j n hn m hm h i hi
    rw [hx] at h
    rw [hx]
    exact K.earlier hn hm h hi

variable {α : Type} [Fintype V] {P : ℕ → V → α}
    {R : LabelTree.Realization P} {C H : ℝ} {M : ℕ} (F : Outline V)
    (A : StagePlan R.p C H M F.last)
    {T : Outline.Charts R (ℕ × Finset V) (4*C) M} {w : History ℕ V}

theorem belongs {m i : ℕ} (hm : m ∈ A.scales) (hi : 2^i ≤ m) :
    i ∈ (F.program T).stages := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_lt
  exact lt_of_not_ge fun h => (A.upper _ hm).not_ge
    ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hi)

theorem charges_of_history
    (ha : F.Built (MonitorExp.Late.K C) H (StagePlan.recipe F E.N A) T)
    (hw : F.Admitted T w) (hme : ∀ a : E.X, a.val.m ∈ A.scales)
    (hreq : FullRequests E K hK J B c (fun m => (A.requests m).U)) :
    FullCharges E K hK J B c ((F.frame R (ℕ × Finset V) (4*C) M).trace E.N T w) := by
  intro a h t ht b
  have hm := hme a
  have hi := dyadic_le (E.word_ok a).1.step.pos (le_refl (balance a.val.m))
  have hs := belongs F A (T := T) hm hi
  have hall : A.holds (balance a.val.m)
      ((F.frame R (ℕ × Finset V) (4*C) M).trace E.N T w) :=
    Outline.from_prefix (E := A.holds) ha (mem_range.mp hs) w (hw.valid _)
  exact hall _ hm _ (hreq a h t ht b) (Nat.le_log_of_pow_le (by decide : 1 < 2) hi)

theorem full_of_history
    (ha : F.Built (MonitorExp.Late.K C) H (StagePlan.recipe F E.N A) T)
    (hw : F.Admitted T w)
    (hx : ∀ i, F.index i = K.site i) (hfirst : ∀ n < E.N, F.first n = J (E.slow n))
    (hme : ∀ a : E.X, a.val.m ∈ A.scales)
    (hreq : FullRequests E K hK J B c (fun m => (A.requests m).U))
    {l C₀ : ℝ} (hr : FullRoom E K B c l C₀) :
    FullCaps E (F.program T) w C₀ := by
  let D := F.frame R (ℕ × Finset V) (4*C) M
  have hD : D.Coherent E.N := frame_coherent E K J D hx hfirst hK
  refine full_caps E K hK J B c (F.program T) w (D.trace E.N T w) ?_ ?_ hr
    (charges_of_history E K hK J B c F A ha hw hme hreq)
  · intro j n hn
    have h := D.trace_read E.N T hD w j hn
    rw [show D.index j = K.site j from hx j] at h
    exact h
  · intro a i hi
    exact belongs F A (hme a) (dyadic_le (E.word_ok a).1.step.pos hi)

variable (f : ∀ d, ↥(E.piece d).keep → Fin (E.piece d).M)
    {β : ℝ} {e : ℕ → ℝ}

theorem side_of_history
    (ha : F.Built (MonitorExp.Late.K C) H (StagePlan.recipe F E.N A) T)
    (hw : F.Admitted T w)
    (hx : ∀ i, F.index i = K.site i) (hfirst : ∀ n < E.N, F.first n = J (E.slow n))
    (hme : ∀ a : E.Y, a.val.m ∈ A.scales)
    (hseg : A.segment = segment E K hK f)
    (hs : Segments E.piece c E.M)
    (hc : Conclusion E.word E.piece B E.exceptional c β E.ratio e E.M J f)
    (hβ : β ≤ δ)
    {l C₀ : ℝ} (hl : l ≤ c.b*c.c) (hm : ∀ m ≥ E.M, Balance.Margin l C₀ m) :
    SideRows E (F.program T) w := by
  let D := F.frame R (ℕ × Finset V) (4*C) M
  have hD : D.Coherent E.N := frame_coherent E K J D hx hfirst hK
  let eligible := fun i => D.available E.N (D.past T i) i (before F.base i w)
  let rows := fun i m => ((F.chosen T i w).rows.data m).light
  refine side_rows_of_segment E K hK f hs hc.toAssignment hβ (F.program T) w hfirst
    eligible hx ?_ A.scales rows hme ?_ (fun m _ i _ => F.pass T w i m .light) hl hm
  · intro i n hn
    have he := D.available_iff E.N T hD i (before F.base i w) hn
    rw [show D.index i = K.site i from hx i] at he
    exact he.symm.trans (D.past_available E.N T i _ _).symm
  · intro m hm i hi
    rw [← hseg]
    have hb := ha.inputs (belongs F A (T := T) hm hi) (hw.valid i)
    exact hb.2.1.1 m (mem_filter.mpr ⟨hm,hi⟩)

theorem catalog_of_history
    (ha : F.Built (MonitorExp.Late.K C) H (StagePlan.recipe F E.N A) T)
    (hw : F.Admitted T w)
    (hx : ∀ i, F.index i = K.site i) (hfirst : ∀ n < E.N, F.first n = J (E.slow n))
    (hroute : ∀ n < E.N, (F.program T).Route w n)
    (hmf : ∀ a : E.X, a.val.m ∈ A.scales)
    (hms : ∀ a : E.Y, a.val.m ∈ A.scales)
    (hreq : FullRequests E K hK J B c (fun m => (A.requests m).U))
    (hseg : A.segment = segment E K hK f)
    (hs : Segments E.piece c E.M)
    (hc : Conclusion E.word E.piece B E.exceptional c β E.ratio e E.M J f)
    (hβ : β ≤ δ)
    {l C₀ : ℝ} (hl : l ≤ c.b*c.c) (hr : FullRoom E K B c l C₀)
    (hE : Complete E) (hM : E.M ≤ E.c.start)
    (hstart : 2 ≤ E.c.lower * E.c.start) :
    (F.program T).Catalog E.c E.N E.slow (regular E) w :=
  catalog E hE hM hstart
    (full_rows E (E.word_late hc) hβ (F.program T) w hfirst hroute hr.lower hr.margin
      (full_of_history E K hK J B c F A ha hw hx hfirst hmf hreq hr))
    (side_of_history E K hK J B c F A f ha hw hx hfirst hms hseg hs hc hβ hl hr.margin)

#print axioms charges_of_history
#print axioms full_of_history
#print axioms side_of_history
#print axioms catalog_of_history
end MonitorMerge