import LevelProductCentral
import Mathlib.Order.Interval.Finset.Nat

/-!
# Cells of consecutive ordinary levels

A cell is a closed, nonempty integer interval of actual ordinary levels.
Its persistent factor H is active throughout the cell and Q consists of
all other varying atoms. The central product is available on every cell.
For a terminal cell the entire hull is a product, and its endpoint
centers can move by at most the mass of Q.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

structure Cell (P : Type) [Fintype P] where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  bound : hi ≤ Fintype.card P

namespace Cell

variable {P : Type} [Fintype P] {c d e : Cell P} {t : ℕ}

def At (c : Cell P) (t : ℕ) := c.lo ≤ t ∧ t ≤ c.hi

def Inside (d c : Cell P) := c.lo ≤ d.lo ∧ d.hi ≤ c.hi

def span (c : Cell P) := c.hi - c.lo

def levels (c : Cell P) : Finset ℕ := Icc c.lo c.hi

theorem mem_levels : t ∈ c.levels ↔ c.At t := mem_Icc

theorem lo_at (c : Cell P) : c.At c.lo := ⟨le_rfl,c.ordered⟩

theorem hi_at (c : Cell P) : c.At c.hi := ⟨c.ordered,le_rfl⟩

theorem At.bound (h : c.At t) : t ≤ Fintype.card P := h.2.trans c.bound

theorem Inside.at_parent (hd : d.Inside c) (h : d.At t) : c.At t :=
  ⟨hd.1.trans h.1, h.2.trans hd.2⟩

theorem Inside.trans (h : e.Inside d) (h' : d.Inside c) : e.Inside c :=
  ⟨h'.1.trans h.1,h.2.trans h'.2⟩

theorem inside_self (c : Cell P) : c.Inside c := ⟨le_rfl,le_rfl⟩

theorem ext_levels (he : ∀ t, c.At t ↔ d.At t) : c = d := by
  have hl := le_antisymm ((he _).mpr d.lo_at).1 ((he _).mp c.lo_at).1
  have hh := le_antisymm ((he _).mp c.hi_at).2 ((he _).mpr d.hi_at).2
  cases c
  cases d
  simp only at hl hh
  congr

variable [PartialOrder P] {x : P} {I : Finset P}

def H (c : Cell P) : Finset P := F P c.lo c.hi
def whole (c : Cell P) : Finset P := V P c.lo c.hi
def Q (c : Cell P) : Finset P := c.whole \ c.H
def pre (c : Cell P) : Finset P := Pre c.whole c.H
def post (c : Cell P) : Finset P := Post c.whole c.H
def Q₀ (c : Cell P) : Finset P := Free c.whole c.H
def base (c : Cell P) : Finset P := A P c.lo ∪ c.pre
def ceiling (c : Cell P) : Finset P := B P c.hi \ c.post
def central (c : Cell P) : Finset (Finset P) := interval c.base c.ceiling
def Terminal (c : Cell P) : Prop := Parallel c.H c.Q

theorem mem_H : x ∈ c.H ↔ first x ≤ c.lo ∧ c.hi ≤ last x :=
  F_switch (c.ordered.trans c.bound)

theorem mem_whole : x ∈ c.whole ↔ first x ≤ c.hi ∧ c.lo ≤ last x :=
  V_switch c.bound

theorem mem_Q : x ∈ c.Q ↔ x ∈ c.whole ∧ x ∉ c.H := mem_sdiff

theorem H_whole (c : Cell P) : c.H ⊆ c.whole := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_H.mp hx
  exact mem_whole.mpr ⟨h₁.trans c.ordered,c.ordered.trans h₂⟩

theorem H_convex (c : Cell P) : OrderConvex c.H :=
  convex_gap (A_ideal (t := c.hi)) (B_ideal (t := c.lo)) (fun _ => mem_F)

theorem H_active (ht : c.At t) : c.H ⊆ U P t :=
  fun _ hx => (persistent_iff c.ordered c.bound).mp hx t ht.1 ht.2

theorem Inside.whole_sub (h : d.Inside c) : d.whole ⊆ c.whole :=
  V_shrink h.1 d.ordered h.2 c.bound

theorem Inside.persistent (h : d.Inside c) : c.H ⊆ d.H :=
  F_shrink h.1 d.ordered h.2 c.bound

theorem Inside.moving (h : d.Inside c) : d.Q ⊆ c.Q := by
  intro x hx
  obtain ⟨hw,hn⟩ := mem_Q.mp hx
  exact mem_Q.mpr ⟨h.whole_sub hw,fun hp => hn (h.persistent hp)⟩

theorem Q_switch (hx : x ∈ c.Q) :
    (c.lo < first x ∧ first x ≤ c.hi) ∨ (c.lo < last x + 1 ∧ last x + 1 ≤ c.hi) :=
  (moving_switch c.ordered c.bound).mp (mem_Q.mp hx)

theorem Q_twice (hsep : c.hi < d.lo) (hx : x ∈ c.Q) (hx' : x ∈ d.Q) :
    c.lo < first x ∧ first x ≤ c.hi ∧ d.lo < last x + 1 ∧ last x + 1 ≤ d.hi ∧
    ∀ t, c.hi ≤ t → t ≤ last x → x ∈ U P t :=
  moving_twice c.ordered hsep d.ordered d.bound (mem_Q.mp hx) (mem_Q.mp hx')

theorem Q₀_subset (c : Cell P) : c.Q₀ ⊆ c.Q :=
  fun _ hx => mem_Q.mpr ⟨(mem_Free.mp hx).1,free_not_mem hx⟩

theorem Q₀_switch (hx : x ∈ c.Q₀) :
    (c.lo < first x ∧ first x ≤ c.hi) ∨ (c.lo < last x + 1 ∧ last x + 1 ≤ c.hi) :=
  Q_switch (c.Q₀_subset hx)

theorem pre_status (hx : x ∈ c.pre) : first x < c.lo ∧ c.lo ≤ last x ∧ last x < c.hi := by
  obtain ⟨hw, hn, y, hy, hxy⟩ := mem_Pre.mp hx
  have hlt := first_strict (lt_of_le_of_ne hxy (fun e => hn (e.symm ▸ hy)))
  have hfirst := hlt.trans_le (mem_H.mp hy).1
  exact ⟨hfirst,(mem_whole.mp hw).2,lt_of_not_ge (fun h => hn (mem_H.mpr ⟨hfirst.le,h⟩))⟩

theorem post_status (hx : x ∈ c.post) : c.lo < first x ∧ first x ≤ c.hi ∧ c.hi < last x := by
  obtain ⟨hw, hn, y, hy, hyx⟩ := mem_Post.mp hx
  have hlt := last_strict (lt_of_le_of_ne hyx (fun e => hn (e ▸ hy)))
  have hlast := (mem_H.mp hy).2.trans_lt hlt
  exact ⟨lt_of_not_ge (fun h => hn (mem_H.mpr ⟨h,hlast.le⟩)),(mem_whole.mp hw).1,hlast⟩

theorem pre_activity (hx : x ∈ c.pre) (ht : c.At t) :
    x ∈ U P t ↔ t ≤ last x := by
  rw [U_switch ht.bound, and_iff_right ((pre_status hx).1.le.trans ht.1)]

theorem post_activity (hx : x ∈ c.post) (ht : c.At t) :
    x ∈ U P t ↔ first x ≤ t := by
  rw [U_switch ht.bound, and_iff_left (ht.2.trans (post_status hx).2.2.le)]

theorem terminal_iff : c.Terminal ↔ c.pre = ∅ ∧ c.post = ∅ := by
  constructor
  · intro ht
    constructor
    · apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hw,hn,y,hy,hxy⟩ := mem_Pre.mp hx
      exact (ht hy (mem_Q.mpr ⟨hw,hn⟩)).2 hxy
    · apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hw,hn,y,hy,hyx⟩ := mem_Post.mp hx
      exact (ht hy (mem_Q.mpr ⟨hw,hn⟩)).1 hyx
  · rintro ⟨hp,hq⟩ y hy x hx
    obtain ⟨hw,hn⟩ := mem_Q.mp hx
    constructor
    · intro hyx
      have hx' : x ∈ c.post := mem_Post.mpr ⟨hw,hn,y,hy,hyx⟩
      rw [hq] at hx'
      exact notMem_empty _ hx'
    · intro hxy
      have hx' : x ∈ c.pre := mem_Pre.mpr ⟨hw,hn,y,hy,hxy⟩
      rw [hp] at hx'
      exact notMem_empty _ hx'

theorem central_product (c : Cell P) : Factor c.base c.ceiling c.H c.Q₀ :=
  central_factor A_ideal B_ideal (A_subset_B_of_le c.ordered c.bound)
    V_gap c.H_convex c.H_whole

theorem central_subset (c : Cell P) : c.central ⊆ hull P c.lo c.hi := by
  intro I hi
  obtain ⟨hd,hl,hr⟩ := mem_interval.mp hi
  exact mem_hull.mpr ⟨hd,subset_union_left.trans hl,hr.trans sdiff_subset⟩

theorem terminal_product (ht : c.Terminal) :
    Factor (A P c.lo) (B P c.hi) c.H c.Q := by
  refine ⟨A_ideal,B_ideal,A_subset_B_of_le c.ordered c.bound,?_,ht⟩
  intro x
  rw [mem_union,mem_Q,← mem_V]
  change (x ∈ c.H ∨ x ∈ c.whole ∧ x ∉ c.H) ↔ x ∈ c.whole
  constructor
  · exact fun h => h.elim (fun hp => c.H_whole hp) And.left
  · intro hw
    by_cases hp : x ∈ c.H
    · exact .inl hp
    · exact .inr ⟨hw,hp⟩

theorem terminal_count (ht : c.Terminal) :
    (hull P c.lo c.hi).card = J c.H * J c.Q :=
  (terminal_product ht).count

theorem endpoint_atoms (c : Cell P) : A P c.hi \ A P c.lo ⊆ c.Q := by
  intro x hx
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  exact mem_Q.mpr ⟨mem_V.mpr ⟨A_subset_B c.bound ha,hn⟩,
    fun hf => (mem_F.mp hf).2 ha⟩

/-- Only atoms of Q can account for a change in the lower center. -/
theorem endpoint_rank (c : Cell P) (a : P → ℕ) (s : ℤ) :
    0 ≤ rank s a (A P c.hi) - rank s a (A P c.lo) ∧
    rank s a (A P c.hi) - rank s a (A P c.lo) ≤ mass a c.Q := by
  have hgap : IsGap (A P c.lo) (A P c.hi) (A P c.hi \ A P c.lo) := fun _ => mem_sdiff
  have he := rank_gap a s hgap (A_mono c.ordered c.bound)
  have hm := mass_mono a c.endpoint_atoms
  omega

theorem ideal_hull (ht : c.At I.card) (hi : I ∈ ideals P) : I ∈ hull P c.lo c.hi :=
  band_hull c.bound (mem_band.mpr ⟨hi, ht.1, ht.2⟩)

theorem H_count_le (ht : c.At t) : J c.H ≤ J (U P t) := J_mono (H_active ht)

theorem H_count_le_D (c : Cell P) : J c.H ≤ D P :=
  (H_count_le c.lo_at).trans (active_le_D c.lo_at.bound)

end Cell

#print axioms Cell.Q_switch
#print axioms Cell.pre_status
#print axioms Cell.post_status
#print axioms Cell.central_product
#print axioms Cell.terminal_product
#print axioms Cell.terminal_count
#print axioms Cell.endpoint_rank
#print axioms Cell.H_count_le_D

end LevelProduct
