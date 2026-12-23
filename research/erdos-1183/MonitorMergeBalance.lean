import MonitorMergeLift
import LabelPrefixLight
import MonitorMergeMarker
import StageLawArray

/-!
# Actual products on the cyclic partition of a light segment

A realizing progression and a chosen row give a lifted record with
the required scale. Filtering by eligibility on either representation
gives the same active support. Distinctness follows from properness
of the row map on the slow alphabet.
-/

set_option autoImplicit false
open Finset MonitorLists LocalDeletion LocalDeletion.Marker.Data StageLaw StageRaw
open scoped Classical
noncomputable section

namespace MonitorMerge.Lifted

variable {L V D X : Type} [DecidableEq L] [LinearOrder V] [Fintype X]
  {N : ℕ} {K : LabelPrefix.Keys L V N} {F : LabelPrefix.Family K D X}
  {S : D → Segment L} (P : LabelPrefix.Layout F S)
  (f : ∀ d, ↥(S d).keep → Fin (S d).M)
  (eligible : V → Prop) (sign : Signing ℕ V ℕ)
  {i m : ℕ} (w : History ℕ V)

theorem part_sites (hx : sign.index i = K.site i)
    (hel : ∀ n < N, sign.active i (before sign.base i w) n ↔ eligible (K.site i n))
    (a : X) (hm : (S (F.base a)).scale = m)
    (hpos : 0 < (S (F.base a)).M) (u : Fin (S (F.base a)).M) :
    ∃ r ∈ (family (P.lift i) f eligible m).R,
      (family (P.lift i) f eligible m).sites r =
        activeSites sign i w (F.pos a) (P.part f a hpos u) := by
  obtain ⟨r,hr,hrow⟩ := P.part_row f i a hpos u
  refine ⟨r,?_,?_⟩
  · rw [mem]
    change (S (F.root r.1)).scale = m
    rw [hr,F.root_read,hm]
  · change ((P.lift i).row f r).filter eligible = _
    rw [hrow,filter_image,activeSites,hx]
    refine congrArg (fun T : Finset ℕ => T.image (K.site i ∘ F.pos a)) ?_
    apply filter_congr
    intro z hz
    have hlen : z < F.len (F.base a) :=
      mem_range.mp (mem_sdiff.mp (mem_filter.mp hz).1).1
    exact (hel (F.pos a z) (F.fits a z hlen)).symm

theorem part_product (hx : sign.index i = K.site i)
    (hel : ∀ n < N, sign.active i (before sign.base i w) n ↔ eligible (K.site i n))
    (hf : ∀ d, (S d).Good (f d))
    (ht : PassAll ((family (P.lift i) f eligible m).light i m)
      (sample (sign.decision i (before sign.base i w)) (w i)))
    (a : X) (hm : (S (F.base a)).scale = m)
    (hpos : 0 < (S (F.base a)).M) (u : Fin (S (F.base a)).M) (b : Bool) :
    (∏ z ∈ P.part f a hpos u,
        factor (1/2) b (sign.read i (F.start a + z * F.step a) w)) ≤
      (2:ℝ)^((m:ℝ)^(0.94:ℝ) + gamma i * (P.part f a hpos u).card) := by
  obtain ⟨r,hr,he⟩ := part_sites P f eligible sign w hx hel a hm hpos u
  refine (family (P.lift i) f eligible m).read_bound sign i w (F.pos a)
    (P.part f a hpos u) m ?_ ht hr he b
  rw [hx]
  exact (P.part_inj f hf i a hpos u).mono (filter_subset _ _)

#print axioms part_product

/-- The full segment geometry suffices for all eligibility choices at scale m. -/
theorem of_records [Fintype D] {β : Type} {p : ℝ → V → β}
    {C B A : ℝ} {c : Constants} {n₀ : ℕ}
    (h : Segments S c n₀)
    (hm : 1 ≤ (m:ℝ)) (hi : i ≤ balance m) (hb : 0 ≤ B)
    (hpath : ∑ l ∈ Icc 1 i, Real.logb 2 (K.Q l) ≤ B * (2:ℝ)^i)
    (hcost : c.K + 1 / Real.log 2 + 6*B ≤ C) (hcost' : A + 1 / Real.log 2 ≤ C)
    (h4 : ∀ T : Finset V, T.card = 4 →
      ((LabelPrefix.Layout.extended (F := F) (S := S) i m T).card : ℝ) ≤
        bits (A * (m:ℝ) ^ (0.30:ℝ)))
    (hsize : ∀ d, (S d).scale = m → F.len d ≤ m)
    (hblock : ∀ a, (S (F.base a)).scale = m → ∀ u < F.len (F.base a),
      ∀ v < F.len (F.base a),
      p (2 * (m:ℝ) ^ (1.001:ℝ)) (K.site i (F.pos a u)) =
        p (2 * (m:ℝ) ^ (1.001:ℝ)) (K.site i (F.pos a v))) :
    (family (P.lift i) f eligible m).Bounds p m C := by
  apply bounds
  refine inputs (P.lift i) f h hm hi K.slot_pos hb ?_ hcost hcost' ?_ ?_ ?_
  · rw [K.slot_sum]
    exact hpath
  · intro T hT
    exact (Nat.cast_le.mpr (card_le_card (P.records_sub i m T))).trans (h4 T hT)
  · intro d hd
    rw [Fintype.card_congr (P.order d),Fintype.card_fin]
    exact hsize d hd
  · intro e he u v
    exact hblock (F.rep e) he _ (P.within _ u.val) _ (P.within _ v.val)

#print axioms of_records

end MonitorMerge.Lifted
end

/-!
# From a cyclic segment allocation to the balance monitor

Each tested light segment has one allocation, shared by all stages.
The marker estimate holds after adding the rows, with repeated slow
letters counted at their actual positions. The separate product of
each active row then supplies the balance gains in both orientations.
-/

set_option autoImplicit false
open Finset LocalDeletion LocalDeletion.Marker.Data MonitorLists StageLaw
open ForcedWord (mark δ)
open scoped Classical
noncomputable section

namespace MonitorMerge.Lifted

variable {L V D X W H : Type} [DecidableEq L] [LinearOrder V] [Fintype X]
  {N : ℕ} {K : LabelPrefix.Keys L V N} {F : LabelPrefix.Family K D X}
  {S : D → Segment L} (P : LabelPrefix.Layout F S)
  {f : ∀ d, ↥(S d).keep → Fin (S d).M}
  {J : L → ℕ} {β : ℝ} [Fintype W] {A : W → Word L H} {B : ℕ → H → ℝ}

include P in
omit [LinearOrder V] [Fintype X] in
theorem markers (h : Assignment A S B β J f) (hβ : β ≤ δ)
    (first : ℕ → ℕ) (hfirst : ∀ n < N, first n = J (K.slow n))
    (a : X) (q : ℕ) :
    (∑ z ∈ LabelPrefix.Layout.light (S := S) (F := F) a, mark (q < first (F.pos a z))) ≤
      δ * (LabelPrefix.Layout.light (S := S) (F := F) a).card := by
  rw [P.light_eq a,sum_image (P.coord_inj _).injOn,card_image_of_injOn (P.coord_inj _).injOn,
    card_univ,mul_comm δ]
  refine le_trans ?_ ((pool_marker (h.valid (F.base a)) (h.rows (F.base a)) q).trans
    (mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)))
  refine le_of_eq (sum_congr rfl ?_)
  intro t _
  change mark (q < first (F.pos a (P.idx _ t.val))) =
    mark (q < J ((S (F.base a)).letter t.val))
  have hz : F.pos a (P.idx _ t.val) < N := F.fits a _ (P.within _ t.val)
  rw [hfirst _ hz,P.slow]

theorem light_monitor (h : Assignment A S B β J f) (hβ : β ≤ δ)
    (Z : Program V) (w : History ℕ V) (hfirst : ∀ n < N, Z.first n = J (K.slow n))
    (eligible : ℕ → V → Prop) {m : ℕ}
    (hx : ∀ i ∈ Z.through m, Z.index i = K.site i)
    (hel : ∀ i ∈ Z.through m, ∀ n < N,
      Z.active i (before Z.base i w) n ↔ eligible i (K.site i n))
    (ht : ∀ i ∈ Z.through m, PassAll ((family (P.lift i) f (eligible i) m).light i m)
      (sample (Z.decision i (before Z.base i w)) (w i)))
    (a : X) (hm : (S (F.base a)).scale = m)
    (hpos : 0 < (S (F.base a)).M)
    {l C : ℝ} (hmargin : Balance.Margin l C m)
    (hk : l * m ≤ 4 * (LabelPrefix.Layout.light (S := S) (F := F) a).card) :
    Z.Monitored w m (F.start a) (F.step a)
      (ForcedWord.light K.slow m (F.start a) (F.step a) (F.len (F.base a))) := by
  subst m
  refine Z.light_monitor (R := univ) (f := P.rowMap f (F.base a) hpos)
    hmargin hk (markers P h hβ Z.first hfirst a _)
    (fun _ _ => mem_univ _) ?_ ?_
  · rw [card_univ,Fintype.card_fin,← show (4/100:ℝ) = 0.04 by norm_num]
    exact (S (F.base a)).small
  · intro b i hi u _
    exact part_product P f (eligible i) Z.toSigning w (hx i hi) (hel i hi)
      h.valid (ht i hi) a rfl hpos u b

include P in
omit [LinearOrder V] [Fintype X] in
theorem initial {c : Constants} {n₀ : ℕ} {m : ℕ}
    (g : ∀ d, ↥(S d).keep → Fin (S d).M) (a : X)
    (hs : (S (F.base a)).Input c n₀) (hm : (S (F.base a)).scale = m)
    (hc : 0 < m) :
    0 < (S (F.base a)).M ∧
      c.b * c.c * m ≤ 4 * (LabelPrefix.Layout.light (S := S) (F := F) a).card := by
  subst m
  have hlen := hs.longer
  have hm := hs.many
  have hs' : (S (F.base a)).original ≤ 4 * (S (F.base a)).keep.card := by omega
  have hp : (0:ℝ) < (S (F.base a)).original :=
    (mul_pos (mul_pos c.hb c.hc) (Nat.cast_pos.mpr hc)).trans_le hs.width
  have hp' := Nat.cast_pos.mp hp
  have hn : 0 < (S (F.base a)).keep.card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hn
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) (g (F.base a) ⟨z,hz⟩).isLt, hs.width.trans ?_⟩
  rw [P.light_eq a,card_image_of_injOn (P.coord_inj _).injOn,card_univ,Fintype.card_coe]
  exact_mod_cast hs'

theorem monitor_of_segments {c : Constants} {n₀ : ℕ} [Fintype D]
    (hs : Segments S c n₀) (h : Assignment A S B β J f) (hβ : β ≤ δ)
    (Z : Program V) (w : History ℕ V) (hfirst : ∀ n < N, Z.first n = J (K.slow n))
    (eligible : ℕ → V → Prop) {m : ℕ}
    (hx : ∀ i ∈ Z.through m, Z.index i = K.site i)
    (hel : ∀ i ∈ Z.through m, ∀ n < N,
      Z.active i (before Z.base i w) n ↔ eligible i (K.site i n))
    (ht : ∀ i ∈ Z.through m, PassAll ((family (P.lift i) f (eligible i) m).light i m)
      (sample (Z.decision i (before Z.base i w)) (w i)))
    (a : X) (hm : (S (F.base a)).scale = m)
    (hc : 0 < m) {l C : ℝ} (hl : l ≤ c.b*c.c) (hmargin : Balance.Margin l C m) :
    Z.Monitored w m (F.start a) (F.step a)
      (ForcedWord.light K.slow m (F.start a) (F.step a) (F.len (F.base a))) := by
  obtain ⟨hpos,hk⟩ := initial P f a (hs.input _) hm hc
  exact light_monitor P h hβ Z w hfirst eligible hx hel ht a hm hpos hmargin
    ((mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans hk)

#print axioms markers
#print axioms light_monitor
#print axioms monitor_of_segments
end MonitorMerge.Lifted