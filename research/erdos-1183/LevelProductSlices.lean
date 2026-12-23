import LevelProductPartition

/-!
# Counting exactly the levels assigned to terminal products

The product of a terminal cell describes its hull. The slice retains
precisely the pairs whose total size lies in the prescribed interval.
A sum on the parent band splits into sums over the slices with no
overlap, even when different hulls have common ideals.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [Fintype P] [PartialOrder P] {c : Cell P}
variable {M : Type} [AddCommMonoid M]

namespace Cell
variable {p : Finset P × Finset P}

def pairs (c : Cell P) := localIdeals c.H ×ˢ localIdeals c.Q

def row (c : Cell P) (p : Finset P × Finset P) := fill (A P c.lo) p.1 p.2

def slice (c : Cell P) := c.pairs.filter
  (fun p => c.At ((A P c.lo).card + p.1.card + p.2.card))

theorem mem_slice : p ∈ c.slice ↔
    (p.1 ∈ localIdeals c.H ∧ p.2 ∈ localIdeals c.Q) ∧
    c.At ((A P c.lo).card + p.1.card + p.2.card) := by
  rw [slice,mem_filter,pairs,mem_product]

theorem row_band (ht : c.Terminal) (hp : p ∈ c.slice) :
    c.row p ∈ band P c.lo c.hi := by
  obtain ⟨⟨hi,hk⟩,ha⟩ := mem_slice.mp hp
  have hf := terminal_product ht
  refine mem_band.mpr ⟨(mem_interval.mp (hf.assemble hi hk)).1,?_⟩
  rw [row,hf.fill_card hi hk]
  exact ha

theorem slice_image (ht : c.Terminal) : c.slice.image c.row = band P c.lo c.hi := by
  have hf := terminal_product ht
  ext I
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact row_band ht hp
  · intro h
    obtain ⟨C,hc,E,he,rfl⟩ := hf.iff_fill.mp (band_hull c.bound h)
    have hsize := (mem_band.mp h).2
    rw [hf.fill_card hc he] at hsize
    exact mem_image.mpr ⟨(C,E),mem_slice.mpr ⟨⟨hc,he⟩,hsize⟩,rfl⟩

theorem row_inj (ht : c.Terminal) : Set.InjOn c.row (c.slice : Set _) := by
  intro p hp q hq he
  obtain ⟨hi,hk⟩ := (mem_slice.mp hp).1
  obtain ⟨hi',hk'⟩ := (mem_slice.mp hq).1
  have hf := terminal_product ht
  have h₁ := (hf.fill_le hi hk hi' hk').mp (le_of_eq he)
  have h₂ := (hf.fill_le hi' hk' hi hk).mp (ge_of_eq he)
  exact Prod.ext (Subset.antisymm h₁.1 h₂.1) (Subset.antisymm h₁.2 h₂.2)

theorem sum_slice (ht : c.Terminal) (f : Finset P → M) :
    (∑ I ∈ band P c.lo c.hi, f I) = ∑ p ∈ c.slice, f (c.row p) := by
  rw [← slice_image ht,sum_image (row_inj ht)]

theorem card_slice (ht : c.Terminal) : (band P c.lo c.hi).card = c.slice.card := by
  rw [← slice_image ht,card_image_of_injOn (row_inj ht)]

theorem slice_bound (c : Cell P) : c.slice.card ≤ J c.H * J c.Q := by
  calc
    _ ≤ c.pairs.card := card_le_card (filter_subset _ _)
    _ = _ := by rw [pairs,card_product,local_card,local_card]

end Cell

namespace Partition
variable {S : Finset (Leaf P)} (h : Partition c S)
include h

theorem band_union : (S.biUnion fun p => band P p.cell.lo p.cell.hi) =
    band P c.lo c.hi := by
  ext I
  rw [mem_biUnion]
  constructor
  · rintro ⟨p,hp,hi⟩
    obtain ⟨hd,ht⟩ := mem_band.mp hi
    exact mem_band.mpr ⟨hd,(h.inside hp).at_parent ht⟩
  · intro hi
    obtain ⟨hd,ht⟩ := mem_band.mp hi
    obtain ⟨p,hp,ht'⟩ := h.covers _ ht
    exact ⟨p,hp,mem_band.mpr ⟨hd,ht'⟩⟩

theorem band_disjoint : (S : Set (Leaf P)).PairwiseDisjoint
    (fun p => band P p.cell.lo p.cell.hi) := by
  intro p hp q hq hne
  apply disjoint_left.mpr
  intro I hi hj
  exact hne (h.unique p hp q hq _ (mem_band.mp hi).2 (mem_band.mp hj).2)

theorem sum_slices (f : Finset P → M) :
    (∑ I ∈ band P c.lo c.hi, f I) =
      ∑ p ∈ S, ∑ y ∈ p.cell.slice, f (p.cell.row y) := by
  rw [← h.band_union,sum_biUnion h.band_disjoint]
  exact sum_congr rfl (fun p hp => Cell.sum_slice (h.terminal _ hp) f)

theorem card_slices : (band P c.lo c.hi).card = ∑ p ∈ S, p.cell.slice.card := by
  rw [← h.band_union,card_biUnion h.band_disjoint]
  exact sum_congr rfl (fun p hp => Cell.card_slice (h.terminal _ hp))

theorem card_bound : (band P c.lo c.hi).card ≤
    ∑ p ∈ S, p.h * J p.cell.Q := by
  rw [h.card_slices]
  exact sum_le_sum (fun p _ => p.cell.slice_bound)

end Partition

#print axioms Cell.slice_image
#print axioms Cell.row_inj
#print axioms Cell.sum_slice
#print axioms Partition.band_union
#print axioms Partition.band_disjoint
#print axioms Partition.sum_slices
#print axioms Partition.card_slices
#print axioms Partition.card_bound

end LevelProduct
