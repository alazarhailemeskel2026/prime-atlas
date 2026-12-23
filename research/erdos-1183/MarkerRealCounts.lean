import MarkerRealRecords
import MarkerRealOverhead

/-!
# From positional costs to unordered through-site counts

Six bounded integer parameters specify the original length, the
anchor, the ordered pair of distinguished positions and the offset
and length of the reported record. For the repeated request, the
two distinguished positions may be outside the reported segment.
No multiplicity of realizations or of witnesses enters the count.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace MarkerReal

abbrev Tags := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def tagSpace (m : ℕ) : Finset Tags :=
  let t := range (m+1)
  t ×ˢ t ×ˢ t ×ˢ t ×ˢ t ×ˢ t

theorem tags_small {m : ℕ} (hm : 2 ≤ m) :
    ((tagSpace m).card:ℝ) ≤ (2:ℝ)^metadata m := by
  have ht : m+1 ≤ m^3 := by
    have h1 : m ≤ m^2 := le_self_pow₀ (by omega) (by decide)
    have h2 := Nat.mul_le_mul_left (m^2) hm
    rw [pow_succ]
    omega
  have h : (tagSpace m).card ≤ m^18 := by
    simp only [tagSpace,card_product,card_range]
    calc
      _ = (m+1)^6 := by ring
      _ ≤ (m^3)^6 := Nat.pow_le_pow_left ht 6
      _ = m^18 := by rw [← pow_mul]
  apply (Nat.cast_le.mpr h).trans
  have hp : 0 < (m:ℝ) := by positivity
  rw [Nat.cast_pow,metadata,show (18:ℝ) = ((18:ℕ):ℝ) by norm_num,← logb_pow,
    rpow_logb (by norm_num) (by norm_num) (by positivity)]

namespace Experiment

variable {L A : Type} (E : Experiment L)
  {m k z i j : ℕ} {u v : L} {R : Request} {a b : Run}

def readAt (a : Run) (r : ℕ) := E.slow (a.pos r)

def observe (k : ℕ) (a : Run) :=
  ((fun t : Fin k => E.readAt a t.val),E.classOf a)

def Extra (R : Request) (v : L) (m z i j : ℕ) (a : Run) : Prop :=
  match R with
  | .one => True
  | .two => (z = i ∧ E.readAt a j = v) ∨ (z = j ∧ E.readAt a i = v)
  | .high r => E.upper r (E.readAt a i) = E.upper r (E.readAt a j)
  | .fixed d => E.classOf a = d ∧ z ∉ E.omitted m a.k d

structure Probe (R : Request) (u v : L) (m z i j : ℕ) (a : Run) : Prop where
  ok : a.Valid E.c E.N E.M
  scale : a.m = m
  through : E.readAt a z = u
  at_site : z < a.k
  pair : i < j
  last : j < a.k
  extra : E.Extra R v m z i j a

def Budget (R : Request) (m : ℕ) (b : ℝ) : Prop :=
  ∀ k z i j (u v : L) (P : Run → Prop), (∀ a, P a → E.Probe R u v m z i j a) →
    (∀ a, P a → a.k = k) → Bits P (E.observe k) b

def crop (side : Bool) (a : Run) := if side then E.cut a else E.full a

def fits (side : Bool) (a : Run) : Prop := 0 < a.k ∧ (side = true → a.off+a.len ≤ a.k ∧ 0 < a.len)

theorem crop_fits {side : Bool} (h : fits side a) :
    (E.crop side a).off + (E.crop side a).len ≤ a.k := by
  cases side with
  | false => simp [crop,full]
  | true => exact (h.2 rfl).1

theorem crop_eq {side : Bool} (hb : fits side b)
    (hm : a.m = b.m) (hk : a.k = k) (hk' : b.k = k)
    (ho : (E.crop side a).off = (E.crop side b).off)
    (hl : (E.crop side a).len = (E.crop side b).len)
    (he : E.observe k a = E.observe k b) : E.crop side a = E.crop side b := by
  have h₀ := hb.1
  have hd : E.classOf a = E.classOf b := congrArg Prod.snd he
  have hw (l : ℕ) (lt : l < k) : E.slow (a.pos l) = E.slow (b.pos l) :=
    congrFun (congrArg Prod.fst he) ⟨l,lt⟩
  have hlen := hk.trans hk'.symm
  cases side with
  | false =>
    change E.full a = E.full b
    unfold full
    rw [hm,hlen,hd]
    congr 1
    funext z
    exact hw (if z < b.k then z else 0) (by split <;> omega)
  | true =>
    change a.off = b.off at ho
    change a.len = b.len at hl
    obtain ⟨hh,hn⟩ := hb.2 rfl
    change E.cut a = E.cut b
    unfold cut
    rw [hm,hlen,ho,hl]
    congr 1
    funext z
    exact hw (b.off + if z < b.len then z else 0) (by split <;> omega)

def Tagged (R : Request) (u v : L) (m : ℕ) (side : Bool) (t : Tags) (a : Run) :=
  E.Probe R u v m t.2.1 t.2.2.1 t.2.2.2.1 a ∧ a.k = t.1 ∧
    (E.crop side a).off = t.2.2.2.2.1 ∧ (E.crop side a).len = t.2.2.2.2.2

def Admits (R : Request) (u v : L) (m : ℕ) (side : Bool) (a : Run) :=
  fits side a ∧ ∃ z i j, E.Probe R u v m z i j a

theorem admits_tag {side : Bool} (h : E.Admits R u v m side a) :
    ∃ t ∈ tagSpace m, E.Tagged R u v m side t a := by
  obtain ⟨ha,z,i,j,hw⟩ := h
  let w := E.crop side a
  have hc : w.off + w.len ≤ a.k := E.crop_fits ha
  refine ⟨(a.k,z,i,j,w.off,w.len),?_,hw,rfl,rfl,rfl⟩
  have hm := hw.ok.short.trans_eq hw.scale
  have hz := hw.at_site
  have hij := hw.pair
  have hj := hw.last
  simp only [tagSpace,mem_product,mem_range]
  omega

theorem Budget.crops {side : Bool} {b : ℝ} (hm : 2 ≤ m) (h : E.Budget R m b) :
    Bits (E.Admits R u v m side) (E.crop side) (metadata m + b) := by
  refine ⟨(tagSpace m).card * ⌊(2:ℝ)^b⌋₊,?_,?_⟩
  · apply Cost.alternatives (tagSpace m) (E.Tagged R u v m side) (fun _ => E.admits_tag)
    intro t
    let P (a : Run) := E.Admits R u v m side a ∧ E.Tagged R u v m side t a
    have hh := h t.1 t.2.1 t.2.2.1 t.2.2.2.1 u v P (fun _ ha => ha.2.1)
      (fun _ ha => ha.2.2.1)
    apply hh.uniform.determines
    intro a ha c hc he
    exact E.crop_eq hc.1.1 (ha.2.1.scale.trans hc.2.1.scale.symm) ha.2.2.1 hc.2.2.1
      (ha.2.2.2.1.trans hc.2.2.2.1.symm) (ha.2.2.2.2.trans hc.2.2.2.2.symm) he
  · rw [Nat.cast_mul,rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (tags_small hm) (Nat.floor_le (by positivity))
      (by positivity) (by positivity)

theorem Budget.card {side : Bool} {b : ℝ} (hm : 2 ≤ m) (h : E.Budget R m b)
    (S : Finset A) (g : A → Stamp L) (hg : Function.Injective g)
    (hw : ∀ a ∈ S, ∃ t, E.Admits R u v m side t ∧ E.crop side t = g a) :
    (S.card:ℝ) ≤ bits (metadata m + b) := by
  obtain ⟨n,⟨T,hT,ht⟩,hn⟩ := Budget.crops E (side:=side) (u:=u) (v:=v) hm h
  have hs : S.image g ⊆ T := by
    intro w hw'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw'
    obtain ⟨t,h₁,h₂⟩ := hw a ha
    exact h₂ ▸ ht t h₁
  rw [← card_image_of_injective S hg]
  exact (Nat.cast_le.mpr ((card_le_card hs).trans hT)).trans hn

#print axioms Budget.crops
#print axioms Budget.card

end Experiment
end MarkerReal
end

/-!
# Exact through-site counts from the four positional budgets

For every main record there is one matrix class. Through-two counts
allow either order of the prescribed letters. The fixed-class estimate
uses only anchors outside the omitted positions. The count for a
segment uses a repeated pair in the original word, with no requirement
that either member of that pair belongs to the segment itself.
-/

set_option autoImplicit false
open Finset LocalDeletion.Marker LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace MarkerReal.Experiment

variable {L : Type} [DecidableEq L] (E : Experiment L)
  {R : Request} {p : Constants} {m : ℕ} {t : ℝ}

def CostBound (R : Request) (m : ℕ) (t : ℝ) : Prop :=
  ∃ b, E.Budget R m b ∧ metadata m + b ≤ t

theorem via_full {u : L} {a : E.X} (hu : u ∈ (E.word (E.base a)).line.sites) :
    ∃ z < a.val.k, E.readAt a.val z = u := by
  obtain ⟨z,hz,he⟩ := mem_image.mp hu
  have ht : z < a.val.k := mem_range.mp hz
  exact ⟨z,ht,(E.at_full a ht).symm.trans he⟩

omit [DecidableEq L] in
theorem CostBound.full (hm : 2 ≤ m) (h : E.CostBound R m t)
    (u v : L) (S : Finset E.W)
    (hw : ∀ a : E.X, E.base a ∈ S → ∃ z i j, E.Probe R u v m z i j a.val) :
    (S.card:ℝ) ≤ bits t := by
  obtain ⟨b,h,hb⟩ := h
  apply le_trans _ (bits_mono hb)
  apply Budget.card E (u:=u) (v:=v) (side:=false) hm h S Subtype.val Subtype.val_injective
  intro w hW
  obtain ⟨a,rfl⟩ := E.get_full w
  exact ⟨a.val,⟨⟨by have := (E.word_ok a).1.length; omega,by simp⟩,hw a hW⟩,rfl⟩

theorem count_one (hm : 2 ≤ m) (h : E.CostBound .one m t) (u : L) :
    ((singles E.word u m).card:ℝ) ≤ bits t := by
  apply CostBound.full E hm h u u
  intro a ha
  obtain ⟨ha,hs⟩ := mem_filter.mp ha
  obtain ⟨z,hz,he⟩ := E.via_full (a:=a) (mem_filter.mp ha).2
  have hc := (E.word_ok a).1
  exact ⟨z,0,1,hc,hs,he,hz,by decide,hc.length,trivial⟩

theorem count_two (hm : 2 ≤ m) (h : E.CostBound .two m t) (u v : L) (hne : u ≠ v) :
    ((pairs E.word u v m).card:ℝ) ≤ bits t := by
  apply CostBound.full E hm h u v
  intro a ha
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  obtain ⟨ha,hs⟩ := mem_filter.mp ha
  obtain ⟨z,hz,he⟩ := E.via_full (a:=a) (mem_filter.mp ha).2
  obtain ⟨r,hr,hf⟩ := E.via_full (a:=a) hb
  have hc := (E.word_ok a).1
  rcases lt_trichotomy z r with h'|h'|h'
  · exact ⟨z,z,r,hc,hs,he,hz,h',hr,Or.inl ⟨rfl,hf⟩⟩
  · subst r; exact (hne (he.symm.trans hf)).elim
  · exact ⟨z,r,z,hc,hs,he,hz,h',hz,Or.inr ⟨rfl,hf⟩⟩

def account (B : ℕ → Code → ℝ) (m : ℕ) (d : E.H) := B m d.val

theorem count_fixed (hm : 2 ≤ m) (d : E.H)
    (h : E.CostBound (.fixed d.val) m t) (u : L) :
    ((bucket E.word m d u).card:ℝ) ≤ bits t := by
  apply CostBound.full E hm h u u
  intro a ha
  have hw := (mem_filter.mp ha).2
  obtain ⟨z,hz,he⟩ := E.via_full (a:=a) ((E.word (E.base a)).through hw)
  have hc := (E.word_ok a).1
  have hm' : a.val.m = m := hw.1
  have hd : E.classOf a.val = d.val := congrArg Subtype.val hw.2.2.1
  refine ⟨z,0,1,hc,hm',he,hz,by decide,hc.length,hd,?_⟩
  intro hn
  apply (mem_sdiff.mp hw.2.2.2).2
  rw [← hm',← hd] at hn
  exact mem_image.mpr ⟨z,hn,(E.at_full a hz).trans he⟩

theorem count_repeated (hm : 2 ≤ m) (h : E.CostBound (.high (m/E.ratio)) m t) (u : L) :
    (((singles E.word u m).filter E.exceptional).card:ℝ) ≤ bits t := by
  apply CostBound.full E hm h u u
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨ha,hs⟩ := mem_filter.mp ha
  obtain ⟨z,hz,hz'⟩ := E.via_full (a:=a) (mem_filter.mp ha).2
  have hw : (E.base a).val.scale = m := hs
  unfold exceptional at he
  rw [hw,E.repeatedAt_base] at he
  obtain ⟨i,j,hij,hj,hij'⟩ := he
  exact ⟨z,i,j,(E.word_ok a).1,hs,hz',hz,hij,hj,hij'⟩

theorem count_side (hm : 2 ≤ m) (h : E.CostBound (.high (segment m)) m t) (u : L) :
    (((univ.filter fun a => ∃ j, (E.piece a).letter j = u).filter
      fun a => (E.piece a).scale = m).card : ℝ) ≤ bits t := by
  obtain ⟨b,h,hb⟩ := h
  apply le_trans _ (bits_mono hb)
  apply Budget.card E (u:=u) (v:=u) (side:=true) hm h _ Subtype.val Subtype.val_injective
  intro w hW
  obtain ⟨a,rfl⟩ := E.get_cut w
  obtain ⟨hW,hs⟩ := mem_filter.mp hW
  obtain ⟨z,hz⟩ := (mem_filter.mp hW).2
  change a.val.m = m at hs
  change Fin a.val.len at z
  have ho := E.side_ok a
  have hh := ho.duplicated
  unfold repeated at hh
  rw [hs] at hh
  obtain ⟨i,j,hij,hj,hij'⟩ := hh
  have hv : 0 < a.val.k := (Nat.zero_lt_succ 1).trans_le ho.valid.length
  have hi := ho.inside
  have hz' := z.isLt
  exact ⟨a.val,⟨⟨hv,fun _ => ⟨hi,by omega⟩⟩,a.val.off+z.val,i,j,ho.valid,hs,
    (E.at_cut a hz').symm.trans hz,by omega,hij,hj,hij'⟩,rfl⟩

/-- Uniform hypotheses at a given scale. The bit cost for the fourth
case depends on the class. The two high projections are deliberately
kept separate. -/
structure Tally (B : ℕ → Code → ℝ) (p : Constants) (e : ℕ → ℝ) (m : ℕ) : Prop where
  large : 2 ≤ m
  low : ∀ d, p.lower m ≤ B m d
  one : E.CostBound .one m (102/100 * p.c * m + e m)
  two : E.CostBound .two m (2/100 * p.c * m + e m)
  fixed : ∀ d, E.CostBound (.fixed d) m (B m d + e m)
  high : E.CostBound (.high (m/E.ratio)) m (repeatCost p E.ratio m + e m)
  side : E.CostBound (.high (segment m)) m (p.K * segment m)

variable {B : ℕ → Code → ℝ} {e : ℕ → ℝ}

theorem slow_counts (hw : p.b * p.c = E.c.lower) (h : ∀ m, E.M ≤ m → E.Tally B p e m) :
    Slow E.word (E.account B) E.exceptional p E.ratio e E.M := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨a,rfl⟩ := E.get_full w
    exact (E.word_ok a).1.large
  · intro w
    change p.b*p.c*w.val.scale ≤ (w.val.sites.card:ℝ)
    rw [E.size,hw]
    obtain ⟨a,rfl⟩ := E.get_full w
    exact (E.word_ok a).1.main.1
  · intro w
    change w.val.sites.card ≤ w.val.scale
    rw [E.size]
    obtain ⟨a,rfl⟩ := E.get_full w
    exact (E.word_ok a).1.short
  · exact fun m hm d => (h m hm).low d.val
  · exact fun u m hm => E.count_one (h m hm).large (h m hm).one u
  · exact fun u v huv m hm => E.count_two (h m hm).large (h m hm).two u v huv
  · exact fun m hm d u => E.count_fixed (h m hm).large d ((h m hm).fixed d.val) u
  · exact fun u m hm => E.count_repeated (h m hm).large (h m hm).high u

theorem piece_input (hw : p.b * p.c = E.c.lower) (w : E.D) :
    (E.piece w).Input p E.M := by
  obtain ⟨a,rfl⟩ := E.get_cut w
  have hh := E.side_ok a
  refine ⟨hh.valid.large,?_,?_,?_⟩
  · rw [hw]
    exact hh.valid.main.1
  · change a.val.k ≤ 2 * Fintype.card (Fin a.val.len)
    rw [Fintype.card_fin]
    exact hh.long
  · change Fintype.card (Fin a.val.len) ≤ 2 * (E.cut a.val).segment.keep.card
    rw [Fintype.card_fin]
    exact hh.many

theorem segment_counts (hw : p.b * p.c = E.c.lower)
    (h : ∀ m, E.M ≤ m → E.Tally B p e m) : Segments E.piece p E.M := by
  refine ⟨E.piece_input hw,?_⟩
  intro u m
  by_cases hm : E.M ≤ m
  · exact E.count_side (h m hm).large (h m hm).side u
  · have h0 : ((univ.filter fun a => ∃ j, (E.piece a).letter j = u).filter
        fun a => (E.piece a).scale = m) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      exact hm ((E.piece_input hw a).large.trans_eq (mem_filter.mp ha).2)
    rw [h0,card_empty,Nat.cast_zero]
    exact (bits_pos _).le

theorem assign [Fintype L] {β : ℝ} (hw : p.b * p.c = E.c.lower)
    (h : ∀ m, E.M ≤ m → E.Tally B p e m) (hM : AtScale p β E.ratio e E.M) :
    ∃ (J : L → ℕ) (f : ∀ i, ↥(E.piece i).keep → Fin (E.piece i).M),
      Conclusion E.word E.piece (E.account B) E.exceptional p β E.ratio e E.M J f ∧
      ∀ i j, (f i j).val = (LocalDeletion.Partition.Cyclic.order (E.piece i).label
        (E.position i) j).val % (E.piece i).M :=
  hM E.word E.piece (E.account B) E.exceptional E.position
    (E.slow_counts hw h) (E.segment_counts hw h)

#print axioms slow_counts
#print axioms segment_counts
#print axioms assign

end MarkerReal.Experiment
end