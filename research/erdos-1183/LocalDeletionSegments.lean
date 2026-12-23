import LocalDeletionCalibration
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# The cyclic allocation of light sites

Sort by first occurrence of the letter and then by original position.
Consecutive positions for the same letter have distinct residues modulo
M. Starting at row zero and continuing across all group boundaries
gives at least floor(number of sites / M) in each row.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Partition
namespace Cyclic

variable {I L : Type} [Fintype I] [DecidableEq L] {M : ℕ}
  (v : I → L) (pos : I ↪ ℕ)

def occurrences (i : I) := (univ.filter fun j => v j = v i).image pos

theorem seen (i : I) : (occurrences v pos i).Nonempty :=
  ⟨pos i,mem_image_of_mem pos (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩

def first (i : I) := (occurrences v pos i).min' (seen v pos i)

theorem first_eq (i j : I) : first v pos i = first v pos j ↔ v i = v j := by
  constructor
  · intro h
    have ha : first v pos i ∈ occurrences v pos i := min'_mem _ _
    have hb : first v pos i ∈ occurrences v pos j := by rw [h]; exact min'_mem _ _
    obtain ⟨a,ha,he⟩ := mem_image.mp ha
    obtain ⟨b,hb,hf⟩ := mem_image.mp hb
    have hab := pos.injective (he.trans hf.symm)
    subst b
    exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
  · intro h
    have he : occurrences v pos i = occurrences v pos j := by simp only [occurrences,h]
    apply le_antisymm
    · have hj : first v pos j ∈ occurrences v pos i := by rw [he]; exact min'_mem _ _
      exact min'_le _ _ hj
    · have hi : first v pos i ∈ occurrences v pos j := by rw [← he]; exact min'_mem _ _
      exact min'_le _ _ hi

def key (i : I) : ℕ ×ₗ ℕ := toLex (first v pos i,pos i)

theorem key_inj : Function.Injective (key v pos) := by
  intro i j h
  exact pos.injective (congrArg (fun k : ℕ ×ₗ ℕ => (ofLex k).2) h)

/-- The position in the concatenation of the groups. -/
def order : I ≃ Fin (Fintype.card I) :=
  letI := LinearOrder.lift' (key v pos) (key_inj v pos)
  (Fintype.orderIsoFinOfCardEq I rfl).symm.toEquiv

theorem order_le (i j : I) :
    (order v pos i).val ≤ (order v pos j).val ↔ key v pos i ≤ key v pos j := by
  letI := LinearOrder.lift' (key v pos) (key_inj v pos)
  exact (Fintype.orderIsoFinOfCardEq I rfl).symm.le_iff_le

theorem grouped {i j l : I} (hij : v i = v j)
    (hil : (order v pos i).val ≤ (order v pos l).val)
    (hlj : (order v pos l).val ≤ (order v pos j).val) :
    v l = v i := by
  have h1 : first v pos i ≤ first v pos l :=
    Prod.Lex.monotone_fst _ _ ((order_le _ _ _ _).mp hil)
  have h2 : first v pos l ≤ first v pos j :=
    Prod.Lex.monotone_fst _ _ ((order_le _ _ _ _).mp hlj)
  exact (first_eq _ _ _ _).mp (le_antisymm
    (h2.trans_eq ((first_eq _ _ _ _).mpr hij).symm) h1)

theorem ordered {i j : I} (hij : v i = v j) :
    (order v pos i).val ≤ (order v pos j).val ↔ pos i ≤ pos j := by
  rw [order_le,key,key,Prod.Lex.toLex_le_toLex]
  simp [(first_eq v pos i j).mpr hij]

theorem span (hm : ∀ u, (univ.filter fun i => v i = u).card ≤ M)
    {i j : I} (hij : v i = v j) :
    (order v pos j).val < (order v pos i).val + M := by
  by_contra! hn
  let a := (order v pos i).val
  have htop (t : Fin (M+1)) : a + t.val ≤ (order v pos j).val :=
    le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ t.isLt) a) hn
  let f (t : Fin (M+1)) := (order v pos).symm
    ⟨a + t.val,(htop t).trans_lt (order v pos j).isLt⟩
  have hpos (t) : (order v pos (f t)).val = a + t.val := by simp [f]
  have hf : Function.Injective f := by
    intro t s he
    have he' := hpos t
    rw [he,hpos] at he'
    exact Fin.ext (Nat.add_left_cancel he'.symm)
  have hb : Set.MapsTo f (univ : Finset (Fin (M+1))) (univ.filter fun l => v l = v i) := by
    intro t _
    refine mem_filter.mpr ⟨mem_univ _,grouped v pos hij ?_ ?_⟩
    · rw [hpos]
      exact Nat.le_add_right _ _
    · rw [hpos]
      exact htop t
  have hc := (card_le_card_of_injOn f hb hf.injOn).trans (hm (v i))
  rw [card_univ,Fintype.card_fin] at hc
  omega

private theorem gap {a b : ℕ} (h : a < b) (hmod : a % M = b % M) :
    a + M ≤ b := by
  have ha := Nat.mod_add_div a M
  have hb := Nat.mod_add_div b M
  have hd : a / M < b / M := by
    by_contra! hh
    have := Nat.mul_le_mul_left M hh
    omega
  have hm := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hd)
  rw [Nat.mul_succ] at hm
  omega

def assign (hM : 0 < M) (i : I) : Fin M :=
  ⟨(order v pos i).val % M,Nat.mod_lt _ hM⟩

theorem proper (hM : 0 < M) (hm : ∀ u, (univ.filter fun i => v i = u).card ≤ M) :
    Proper v (assign v pos hM) := by
  intro i j hij he
  have hp : (order v pos i).val % M = (order v pos j).val % M := congrArg Fin.val he
  apply (order v pos).injective
  apply Fin.ext
  rcases lt_trichotomy (order v pos i).val (order v pos j).val with h|h|h
  · exact False.elim ((span v pos hm hij).not_ge (gap h hp))
  · exact h
  · exact False.elim ((span v pos hm hij.symm).not_ge (gap h hp.symm))

theorem lower (hM : 0 < M) (r : Fin M) :
    Fintype.card I / M ≤ (row (assign v pos hM) r).card := by
  let n := Fintype.card I
  have hb (q : Fin (n / M)) : r.val + q.val * M < Fintype.card I := by
    have h1 := Nat.mul_le_mul_right M (Nat.succ_le_of_lt q.isLt)
    rw [Nat.succ_mul] at h1
    have h2 : n / M * M ≤ n := Nat.div_mul_le_self n M
    change _ < n
    omega
  let f (q : Fin (n / M)) := (order v pos).symm ⟨r.val + q.val * M,hb q⟩
  have he (q) : (order v pos (f q)).val = r.val + q.val * M := by simp [f]
  have hinj : Function.Injective f := by
    intro q s h
    have h1 := he q
    rw [h,he] at h1
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel h1.symm))
  have hm : Set.MapsTo f (univ : Finset (Fin (n / M))) (row (assign v pos hM) r) := by
    intro q _
    apply mem_row.mpr
    apply Fin.ext
    change (order v pos (f q)).val % M = r.val
    rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt r.isLt]
  simpa only [card_univ,Fintype.card_fin] using card_le_card_of_injOn _ hm hinj.injOn

#print axioms proper
#print axioms lower

end Cyclic
end Partition
end LocalDeletion
end

/-!
# Balanced light rows at all scales

The segment inputs are the internal segments with at least half their
sites light, retained once per segment record. They come with the length
of the original word and a one-letter count. Multiplicities, light
membership, the number of rows and the allocation of sites to rows are
all derived here. The allocation uses a balanced proper partition.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data

open Partition Scale

/-- A count through a letter remains valid up to the maximum number of
refinements of each record. -/
theorem expand_count {I : Type} {D : I → Type} (A : Finset I) (S : ∀ i, Finset (D i))
    {a b : ℝ} (hb : 0 ≤ b) (hA : (A.card:ℝ) ≤ a)
    (hS : ∀ i ∈ A, ((S i).card : ℝ) ≤ b) :
    ((A.sigma S).card : ℝ) ≤ b * a := by
  rw [card_sigma, Nat.cast_sum]
  refine (sum_le_sum hS).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hA hb

structure Segment (L : Type) where
  scale : ℕ
  original : ℕ
  I : Type
  [finite : Fintype I]
  letter : I → L

attribute [instance] Segment.finite

variable {L D : Type} [DecidableEq L] {p : Constants} {N : ℕ}

namespace Segment

variable (S : Segment L)

def multiplicity (u : L) := (univ.filter fun i => S.letter i = u).card

def keep := univ.filter fun i => (S.multiplicity (S.letter i) : ℝ) ≤ mult S.scale

def M := S.keep.sup fun i => S.multiplicity (S.letter i)

def label (i : ↥S.keep) := S.letter i.val

structure Input (p : Constants) (N : ℕ) : Prop where
  large : N ≤ S.scale
  width : p.b * p.c * S.scale ≤ S.original
  longer : S.original ≤ 2 * Fintype.card S.I
  many : Fintype.card S.I ≤ 2 * S.keep.card

def Good (f : ↥S.keep → Fin S.M) : Prop :=
  Proper S.label f ∧ ∀ j, S.original / (4 * S.M) ≤ (row f j).card

def line (f : ↥S.keep → Fin S.M) (j : Fin S.M) : Line L :=
  ⟨(row f j).image S.label,S.scale⟩

theorem small : (S.M:ℝ) ≤ mult S.scale := by
  have hM : S.M ≤ ⌊mult S.scale⌋₊ :=
    Finset.sup_le (fun i hi => Nat.le_floor (mem_filter.mp hi).2)
  exact (Nat.cast_le.mpr hM).trans
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem max_count (u : L) : (univ.filter fun i => S.label i = u).card ≤ S.M := by
  let A := univ.filter fun i => S.label i = u
  rcases A.eq_empty_or_nonempty with he|⟨i,hi⟩
  · change A.card ≤ _
    rw [he,card_empty]
    exact Nat.zero_le _
  · have h := Finset.le_sup (f := fun j => S.multiplicity (S.letter j)) i.property
    have hv : S.letter i.val = u := (mem_filter.mp hi).2
    change S.multiplicity (S.letter i.val) ≤ S.M at h
    rw [hv] at h
    refine le_trans ?_ h
    exact card_le_card_of_injOn Subtype.val
      (fun _ hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
      Subtype.val_injective.injOn

variable {S}

theorem Input.positive (h : S.Input p N) (ht : p.Ready S.scale) : 0 < S.M := by
  have hw : (0:ℝ) < S.original := lt_of_lt_of_le
    (mul_pos (mul_pos p.hb p.hc) (zero_lt_one.trans_le ht.one)) h.width
  have hw' : 0 < S.original := by exact_mod_cast hw
  have hn : 0 < S.keep.card := by have := h.longer; have := h.many; omega
  obtain ⟨i,hi⟩ := card_pos.mp hn
  have hm : 0 < (univ.filter fun j => S.label j = S.letter i).card :=
    card_pos.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact hm.trans_le (S.max_count _)

theorem Input.rows (h : S.Input p N) (ht : p.Ready S.scale) :
    ∃ f : ↥S.keep → Fin S.M, S.Good f := by
  have hk : S.original ≤ 4 * Fintype.card ↥S.keep := by
    rw [Fintype.card_coe]
    have := h.longer
    have := h.many
    omega
  exact light_size S.label (h.positive ht) hk S.max_count

theorem Good.width {f : ↥S.keep → Fin S.M} (hf : S.Good f) (j : Fin S.M) :
    (S.line f j).sites.card = (row f j).card := by
  apply card_image_of_injOn
  exact fun i hi l hl he => hf.1 i l he ((mem_row.mp hi).trans (mem_row.mp hl).symm)

theorem Input.lower (h : S.Input p N) (ht : p.Ready S.scale)
    {f : ↥S.keep → Fin S.M} (hf : S.Good f) (j : Fin S.M) :
    p.a * light S.scale ≤ (S.line f j).sites.card := by
  rw [hf.width j]
  exact ht.sized h.width (h.positive ht) S.small (hf.2 j)

end Segment

variable [Fintype D]

/-- A predetermined set of eligible segments, counted once even if their
extension to a word is not unique. -/
structure Segments (S : D → Segment L) (p : Constants) (N : ℕ) : Prop where
  input : ∀ i, (S i).Input p N
  through : ∀ u n, (((univ.filter fun i => ∃ j, (S i).letter j = u).filter
    fun i => (S i).scale = n).card : ℝ) ≤ bits (p.K * segment n)

def rowLines (S : D → Segment L) (f : ∀ i, ↥(S i).keep → Fin (S i).M)
    (j : Σ i, Fin (S i).M) := (S j.1).line (f j.1) j.2

theorem Segments.allocated {S : D → Segment L} (h : Segments S p N)
    (ht : ∀ n : ℕ, N ≤ n → p.Ready n)
    (f : ∀ i, ↥(S i).keep → Fin (S i).M) (hf : ∀ i, (S i).Good (f i)) :
    Lines (rowLines S f) N p.a p.C light := by
  refine ⟨fun j => (h.input j.1).large,fun j =>
    (h.input j.1).lower (ht _ (h.input j.1).large) (hf j.1) j.2,?_⟩
  intro u n
  let A := (univ.filter fun i => ∃ j, (S i).letter j = u).filter fun i => (S i).scale = n
  let T (i : D) := (univ : Finset (Fin (S i).M))
  have hsub : ((univ.filter fun j => u ∈ (rowLines S f j).sites).filter
      fun j => (rowLines S f j).scale = n) ⊆ A.sigma T := by
    rintro ⟨i,j⟩ hj
    obtain ⟨hu,hn⟩ := mem_filter.mp hj
    obtain ⟨t,_,he⟩ := mem_image.mp (mem_filter.mp hu).2
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,⟨t.val,he⟩⟩,hn⟩,mem_univ _⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rcases A.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,card_sigma,sum_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hn : N ≤ n := (mem_filter.mp hi).2 ▸ (h.input i).large
    refine le_trans (expand_count A T (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (h.through u n) ?_) (ht n hn).small
    intro j hj
    rw [show n = (S j).scale from (mem_filter.mp hj).2.symm]
    simpa only [T,card_univ,Fintype.card_fin] using (S j).small

theorem Segments.lines {S : D → Segment L} (h : Segments S p N)
    (ht : ∀ n : ℕ, N ≤ n → p.Ready n) :
    ∃ f : ∀ i, ↥(S i).keep → Fin (S i).M,
      (∀ i, (S i).Good (f i)) ∧ Lines (rowLines S f) N p.a p.C light := by
  choose f hf using fun i => (h.input i).rows (ht _ (h.input i).large)
  exact ⟨f,hf,h.allocated ht f hf⟩

/-- The position maps retain the original position of each light site
before concatenation. The first group starts in row zero. -/
theorem Segments.cyclic {S : D → Segment L} (h : Segments S p N)
    (ht : ∀ n : ℕ, N ≤ n → p.Ready n) (pos : ∀ i, ↥(S i).keep ↪ ℕ) :
    ∃ f : ∀ i, ↥(S i).keep → Fin (S i).M,
      (∀ i, (S i).Good (f i)) ∧
      (∀ i j, (f i j).val =
        (Cyclic.order (S i).label (pos i) j).val % (S i).M) := by
  have hm (i) := (h.input i).positive (ht _ (h.input i).large)
  let f := fun i => Cyclic.assign (S i).label (pos i) (hm i)
  refine ⟨f,?_,fun _ _ => rfl⟩
  intro i
  refine ⟨Cyclic.proper _ _ _ (S i).max_count,fun j => ?_⟩
  have hk : (S i).original / 4 ≤ Fintype.card ↥(S i).keep := by
    rw [Fintype.card_coe]
    have := (h.input i).longer
    have := (h.input i).many
    omega
  rw [← Nat.div_div_eq_div_mul]
  exact (Nat.div_le_div_right hk).trans (Cyclic.lower _ _ _ j)

#print axioms Segments.lines
#print axioms Segments.cyclic

end Data
end Marker
end LocalDeletion
end

/-!
# From unrestricted slow-record counts to the anchored lists

Word indices distinguish records even when their underlying sets of slow
letters agree. The hypotheses give one-letter, two-letter and anchored
matrix-class counts for ordinary records from Section 13. Regularity and
the omission sets are supplied as part of the record. The entire set
of letters, including omitted positions, is used for all pair counts.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data

open Scale

/-- Each index stands for a distinct-letter word with its full metadata. -/
structure Word (L H : Type) where
  line : Line L
  regular : Prop
  matrix : H
  omitted : Finset L

variable {L H W : Type} [DecidableEq L] [Fintype W] {p : Constants} {N : ℕ}
  {B : ℕ → H → ℝ}

namespace Word

variable (w : Word L H)

def anchors := w.line.sites \ w.omitted

def allowed (n : ℕ) (d : H) (u : L) : Prop :=
  w.line.scale = n ∧ w.regular ∧ w.matrix = d ∧ u ∈ w.anchors

theorem through {n : ℕ} {d : H} {u : L} (h : w.allowed n d u) :
    u ∈ w.line.sites := (mem_sdiff.mp h.2.2.2).1

end Word

/-- One-letter and two-letter counts count all records. Matrix counts
use a fixed matrix class and a nonomitted anchor in a regular word. -/
def singles (A : W → Word L H) (u : L) (n : ℕ) :=
  (univ.filter fun i => u ∈ (A i).line.sites).filter fun i => (A i).line.scale = n

def pairs (A : W → Word L H) (u v : L) (n : ℕ) :=
  (singles A u n).filter fun i => v ∈ (A i).line.sites

def bucket (A : W → Word L H) (n : ℕ) (d : H) (u : L) :=
  univ.filter fun i => (A i).allowed n d u

structure Words (A : W → Word L H) (B : ℕ → H → ℝ) (p : Constants) (N : ℕ) : Prop where
  large : ∀ i, N ≤ (A i).line.scale
  width : ∀ i, p.b * p.c * (A i).line.scale ≤ (A i).line.sites.card
  cap : ∀ i, (A i).line.sites.card ≤ (A i).line.scale
  low : ∀ n, N ≤ n → ∀ d, p.lower n ≤ B n d
  one : ∀ u n, ((singles A u n).card:ℝ) ≤ p.whole n
  two : ∀ u v, u ≠ v → ∀ n, ((pairs A u v n).card:ℝ) ≤ p.pairCount n
  fixed : ∀ n d u, ((bucket A n d u).card:ℝ) ≤ bits (B n d + remTerm n)

namespace Words

variable {A : W → Word L H}

theorem lines (h : Words A B p N) (ht : ∀ n : ℕ, N ≤ n → p.Ready n) :
    Lines (fun i => (A i).line) N p.a p.C id := by
  refine ⟨h.large,fun i => ?_,fun u n => ?_⟩
  · change p.a * (A i).line.scale ≤ (A i).line.sites.card
    exact (le_add_of_nonneg_right zero_le_one).trans
      ((ht _ (h.large i)).length.trans (h.width i))
  · change ((singles A u n).card:ℝ) ≤ Real.exp (p.C * n)
    rcases (singles A u n).eq_empty_or_nonempty with he|⟨i,hi⟩
    · rw [he,card_empty,Nat.cast_zero]
      exact (Real.exp_pos _).le
    · have hn : N ≤ n := (mem_filter.mp hi).2 ▸ h.large i
      refine (h.one u n).trans (le_trans ?_ (ht n hn).overhead)
      exact le_mul_of_one_le_left (bits_pos _).le (le_max_left _ _)

/-- The empty family has horizon zero. -/
def scales (A : W → Word L H) := univ.image fun i => (A i).line.scale

def horizon (A : W → Word L H) := (scales A).sup target

def endStage (A : W → Word L H) (n : ↥(scales A)) : Fin (horizon A + 1) :=
  ⟨target n, Nat.lt_succ_of_le (le_sup (f := target) n.property)⟩

abbrev Keys (A : W → Word L H) := ↥(scales A) × H × L

def collection (A : W → Word L H) (B : ℕ → H → ℝ) (p : Constants) (j : Keys A) :
    Raw L (horizon A) where
  scale := j.1.val
  stage := endStage A j.1
  b := Real.log 2 * B j.1.val j.2.1
  anchor := j.2.2
  I := ↥(bucket A j.1.val j.2.1 j.2.2)
  sites i := (A i.val).line.sites
  colors := ⌊p.palette j.1.val⌋₊

theorem large_scale (h : Words A B p N) (n : ↥(scales A)) : N ≤ n.val := by
  obtain ⟨i,_,he⟩ := mem_image.mp n.property
  exact he ▸ h.large i

theorem large_width (h : Words A B p N) (j : Keys A)
    (ht : p.Ready j.1.val) (i : (collection A B p j).I) :
    p.a * j.1.val ≤ ((collection A B p j).off i).card := by
  have hi : (A i.val).allowed j.1.val j.2.1 j.2.2 := (mem_filter.mp i.property).2
  have hw := h.width i.val
  rw [hi.1] at hw
  have he : ((collection A B p j).off i).card + 1 = (A i.val).line.sites.card :=
    card_erase_add_one ((A i.val).through hi)
  have he' : (((collection A B p j).off i).card : ℝ) + 1 = (A i.val).line.sites.card :=
    by exact_mod_cast he
  linarith [ht.length]

theorem pair_bound (h : Words A B p N) (j : Keys A)
    (i : (collection A B p j).I) (u : L) (hu : u ∈ (collection A B p j).off i) :
    ((univ.filter fun i' => i' ≠ i ∧ u ∈ (collection A B p j).off i').card:ℝ) ≤
      p.pairCount j.1.val := by
  have hne : j.2.2 ≠ u := (mem_erase.mp hu).1.symm
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun v => v.val) ?_
    Subtype.val_injective.injOn)) (h.two _ _ hne _)
  intro v hv
  have h1 : (A v.val).allowed j.1.val j.2.1 j.2.2 := (mem_filter.mp v.property).2
  have h2 : u ∈ (A v.val).line.sites := (mem_erase.mp (mem_filter.mp hv).2.2).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,(A v.val).through h1⟩,h1.1⟩,h2⟩

theorem degree (h : Words A B p N) (j : Keys A) (ht : p.Ready j.1.val)
    (i : (collection A B p j).I) :
    (∑ u ∈ (collection A B p j).off i,
      (univ.filter fun v => v ≠ i ∧ u ∈ (collection A B p j).off v).card) <
        (collection A B p j).colors := by
  have hi : (A i.val).allowed j.1.val j.2.1 j.2.2 := (mem_filter.mp i.property).2
  have hcap : ((collection A B p j).off i).card ≤ j.1.val :=
    (card_le_card (erase_subset _ _)).trans ((h.cap i.val).trans_eq hi.1)
  have hc : 1 ≤ p.pairCount j.1.val := by
    rw [Constants.pairCount,bits_eq]
    exact Real.one_le_exp_iff.mpr (mul_nonneg log_two.le
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.hc.le) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  apply Nat.le_floor
  rw [Nat.cast_succ,Nat.cast_sum]
  refine (add_le_add (sum_le_sum (h.pair_bound j i)) hc).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ ht.color
  rw [add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap)
    (zero_le_one.trans hc)) le_rfl

theorem input (h : Words A B p N) (ht : ∀ n : ℕ, N ≤ n → p.Ready n) (j : Keys A) :
    (collection A B p j).Input N p.a := by
  have hn := h.large_scale j.1
  have hs := ht _ hn
  have hb := h.low _ hn j.2.1
  refine ⟨hn,target_le hs.one,h.large_width j hs,hs.minimum hb,?_,?_,?_,h.degree j hs⟩
  · apply Nat.floor_pos.mpr
    rw [Constants.palette,bits_eq]
    exact Real.one_le_exp_iff.mpr (mul_nonneg log_two.le
      (mul_nonneg (mul_nonneg (by norm_num) p.hc.le) (Nat.cast_nonneg _)))
  · exact (Nat.floor_le (bits_pos _).le).trans (hs.colors hb)
  · change (Fintype.card ↥(bucket A j.1.val j.2.1 j.2.2) : ℝ) ≤
      Real.exp (Real.log 2 * B j.1.val j.2.1 + error j.1.val)
    rw [Fintype.card_coe]
    refine (h.fixed _ _ _).trans_eq ?_
    rw [bits_eq,mul_add]
    rfl

#print axioms input

end Words
end Data
end Marker
end LocalDeletion
end

/-!
# Counting choices of an anchor through another letter

The map from the disjoint union of all anchored classes to pairs
(record, anchor) is injective because a record stores both its scale
and its matrix class. Through a specified off-anchor letter, at most
m anchors are possible per record.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data
namespace Words

variable {L H W : Type} [DecidableEq L] [Fintype W] {p : Constants} {N : ℕ}
  {A : W → Word L H} {B : ℕ → H → ℝ}

def forget (A : W → Word L H) (B : ℕ → H → ℝ) (p : Constants)
    (s : Σ j, (collection A B p j).I) : Σ _ : W, L := ⟨s.2.val,s.1.2.2⟩

theorem forget_inj : Function.Injective (forget A B p) := by
  rintro ⟨⟨⟨n,hn⟩,d,u⟩,⟨w,hw⟩⟩ ⟨⟨⟨n',hn'⟩,d',u'⟩,⟨w',hw'⟩⟩ he
  have hw0 : w = w' := congrArg Sigma.fst he
  have hu0 : u = u' := congrArg (fun t : Σ _ : W, L => t.2) he
  subst w' u'
  have h1 : (A w).allowed n d u := (mem_filter.mp hw).2
  have h2 : (A w).allowed n' d' u := (mem_filter.mp hw').2
  have hn0 := h1.1.symm.trans h2.1
  have hd0 := h1.2.2.1.symm.trans h2.2.2.1
  subst n' d'
  rfl

variable [Fintype H] [Fintype L]

theorem hits (h : Words A B p N) (ht : ∀ n : ℕ, N ≤ n → p.Ready n) :
    Raw.Hits (collection A B p) p.C := by
  intro v n
  let T (w : W) := (A w).line.sites
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (t :=
    (singles A v n).sigma (α := fun _ => L) T) (forget A B p) ?_ forget_inj.injOn)) ?_
  · intro s hs
    obtain ⟨hv,hn⟩ := mem_filter.mp hs
    have h1 : (A s.2.val).allowed s.1.1.val s.1.2.1 s.1.2.2 := (mem_filter.mp s.2.property).2
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (mem_erase.mp (mem_filter.mp hv).2).2⟩,h1.1.trans hn⟩,(A s.2.val).through h1⟩
  · rcases (singles A v n).eq_empty_or_nonempty with he|⟨i,hi⟩
    · rw [he,card_sigma,sum_empty,Nat.cast_zero]
      exact (Real.exp_pos _).le
    · have hn : N ≤ n := (mem_filter.mp hi).2 ▸ h.large i
      refine le_trans (expand_count _ T (le_trans zero_le_one (le_max_left _ _))
        (h.one v n) ?_) (ht n hn).overhead
      intro i hi
      exact le_trans (Nat.cast_le.mpr ((h.cap i).trans_eq (mem_filter.mp hi).2)) (le_max_right _ _)

#print axioms hits

end Words
end Data
end Marker
end LocalDeletion
end
