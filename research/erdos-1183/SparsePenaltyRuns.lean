import SparsePenaltyBase
import LevelProductCell
import LevelProductSupport

/-!
# A terminal piece subdivided into runs

A run keeps the persistent factor of its parent terminal piece, even
if more atoms become persistent on the smaller range. Fixing the
persistent ideal gives a copy of the remaining factor. We identify
both endpoints and prove that the portion of the chain on the run
lies in that copy, missing at most 2D ordinary levels there.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical

structure Run (P : Type) [Fintype P] where
  parent : Cell P
  cell : Cell P
  star : Finset P

namespace Run

variable {P : Type} [PartialOrder P] [Fintype P]
variable {C : Finset (Finset P)} {I : Finset P} {u : Run P}

/-- Only the old persistent set is held fixed. -/
def moving (u : Run P) : Finset P := u.cell.whole \ u.parent.H
def lower (u : Run P) : Finset P := fill (A P u.cell.lo) u.star ∅
def upper (u : Run P) : Finset P := fill (A P u.cell.lo) u.star u.moving
def strand (u : Run P) (C : Finset (Finset P)) := C.filter fun I => u.cell.At I.card

def Covered (C : Finset (Finset P)) (c : Cell P) : Prop :=
  ∀ t, c.At t → ∃ I ∈ C, I.card = t

structure Valid (u : Run P) : Prop where
  inside : u.cell.Inside u.parent
  terminal : u.parent.Terminal
  local_star : u.star ∈ localIdeals u.parent.H

structure Traced (C : Finset (Finset P)) (u : Run P) : Prop extends u.Valid where
  covers : Covered C u.cell
  agrees : ∀ I ∈ C, u.cell.At I.card → I ∩ u.parent.H = u.star

theorem mem_moving {x : P} : x ∈ u.moving ↔ x ∈ u.cell.whole ∧ x ∉ u.parent.H :=
  mem_sdiff

omit [PartialOrder P] in
theorem mem_strand : I ∈ u.strand C ↔ I ∈ C ∧ u.cell.At I.card := mem_filter

theorem moving_bound (u : Run P) : u.moving.card ≤ u.cell.span + 2 * D P := by
  have hl := (active_card_le P u.cell.lo).trans (active_le_D u.cell.lo_at.bound)
  have hr := (active_card_le P u.cell.hi).trans (active_le_D u.cell.bound)
  have h := (card_le_card (show u.moving ⊆ V P u.cell.lo u.cell.hi from
    sdiff_subset)).trans (card_V u.cell.ordered u.cell.bound)
  unfold Cell.span
  omega

namespace Valid

theorem moving_sub (hu : u.Valid) : u.moving ⊆ u.parent.Q := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_moving.mp hx
  exact Cell.mem_Q.mpr ⟨hu.inside.whole_sub h₁, h₂⟩

theorem product (hu : u.Valid) :
    Factor (A P u.cell.lo) (B P u.cell.hi) u.parent.H u.moving := by
  refine ⟨A_ideal, B_ideal, A_subset_B_of_le u.cell.ordered u.cell.bound,
    ?_, Parallel.mono hu.terminal Subset.rfl hu.moving_sub⟩
  intro x
  rw [mem_union, mem_moving, ← mem_V]
  have hh : u.parent.H ⊆ u.cell.whole := hu.inside.persistent.trans u.cell.H_whole
  exact ⟨fun h => h.elim (fun hx => hh hx) And.left, fun hx =>
    or_iff_not_imp_left.mpr (fun hn => ⟨hx, hn⟩)⟩

theorem lower_mem (hu : u.Valid) : u.lower ∈ hull P u.cell.lo u.cell.hi :=
  hu.product.assemble hu.local_star (local_empty _)

theorem upper_mem (hu : u.Valid) : u.upper ∈ hull P u.cell.lo u.cell.hi :=
  hu.product.assemble hu.local_star (local_full _)

theorem lower_ideal (hu : u.Valid) : u.lower ∈ ideals P := (mem_hull.mp hu.lower_mem).1

theorem upper_ideal (hu : u.Valid) : u.upper ∈ ideals P := (mem_hull.mp hu.upper_mem).1

theorem lower_upper (hu : u.Valid) : u.lower ⊆ u.upper :=
  (hu.product.fill_le hu.local_star (local_empty _) hu.local_star (local_full _)).mpr
    ⟨Subset.rfl, empty_subset _⟩

theorem gap (hu : u.Valid) : IsGap u.lower u.upper u.moving := by
  intro x
  constructor
  · intro hx
    exact ⟨(hu.product.right_at hx hu.local_star).mpr hx,
      fun h => notMem_empty _ ((hu.product.right_at hx hu.local_star).mp h)⟩
  · rintro ⟨hx, hn⟩
    rcases mem_fill.mp hx with hl | hi | hk
    · exact (hn (mem_fill.mpr (.inl hl))).elim
    · exact (hn (mem_fill.mpr (.inr (.inl hi)))).elim
    · exact hk

theorem lower_rank (hu : u.Valid) (a : P → ℕ) (s : ℤ) :
    rank s a u.lower = rank s a (A P u.cell.lo) + mass a u.star := by
  rw [lower, hu.product.fill_rank hu.local_star (local_empty _) a s]
  simp [mass]

theorem band_count (hu : u.Valid) :
    (band P u.cell.lo u.cell.hi).card ≤ J u.parent.H * J u.moving :=
  (card_le_card (band_hull u.cell.bound)).trans hu.product.count.le

end Valid

namespace Traced

omit [PartialOrder P] in
theorem strand_sub (C : Finset (Finset P)) (u : Run P) : u.strand C ⊆ C :=
  filter_subset _ _

theorem strand_nested (hc : Nested C) (u : Run P) : Nested (u.strand C) :=
  ⟨(strand_sub C u).trans hc.1, fun _ hi _ hj =>
    hc.2 _ (strand_sub C u hi) _ (strand_sub C u hj)⟩

theorem strand_nonempty (hu : Traced C u) : (u.strand C).Nonempty := by
  obtain ⟨I, hi, e⟩ := hu.covers _ u.cell.lo_at
  exact ⟨I, mem_strand.mpr ⟨hi, e.symm ▸ u.cell.lo_at⟩⟩

theorem strand_card (hu : Traced C u) (hc : Nested C) :
    (u.strand C).card = u.cell.span + 1 := by
  have h : (u.strand C).image Finset.card = u.cell.levels := by
    ext t
    rw [mem_image, Cell.mem_levels]
    constructor
    · rintro ⟨I, hi, rfl⟩
      exact (mem_strand.mp hi).2
    · intro ht
      obtain ⟨I, hi, e⟩ := hu.covers _ ht
      exact ⟨I, mem_strand.mpr ⟨hi, e.symm ▸ ht⟩, e⟩
  rw [← card_image_of_injOn (card_inj (strand_nested hc u)), h, Cell.levels,
    Nat.card_Icc, Cell.span]
  have := u.cell.ordered
  omega

theorem missed (hu : Traced C u) (hc : Nested C) :
    u.moving.card + 1 ≤ (u.strand C).card + 2 * D P := by
  rw [hu.strand_card hc]
  have := moving_bound u
  omega

theorem strand_interval (hu : Traced C u) (hc : Nested C) :
    u.strand C ⊆ interval u.lower u.upper := by
  intro I hi
  obtain ⟨hI, ht⟩ := mem_strand.mp hi
  have hh := Cell.ideal_hull ht (hc.1 hI)
  have he := hu.product.recover hh
  rw [hu.agrees I hI ht] at he
  have hk : I ∩ u.moving ∈ localIdeals u.moving := by
    refine mem_local.mpr ⟨inter_subset_right, ?_⟩
    intro x y hx hy hxy
    exact mem_inter.mpr ⟨mem_ideals.mp (hc.1 hI) (mem_inter.mp hy).1 hxy, hx⟩
  apply mem_interval.mpr
  refine ⟨hc.1 hI, ?_, ?_⟩
  · rw [← he]
    exact (hu.product.fill_le hu.local_star (local_empty _) hu.local_star hk).mpr
      ⟨Subset.rfl, empty_subset _⟩
  · rw [← he]
    exact (hu.product.fill_le hu.local_star hk hu.local_star (local_full _)).mpr
      ⟨Subset.rfl, inter_subset_right⟩

end Traced
end Run

#print axioms Run.Valid.product
#print axioms Run.Valid.gap
#print axioms Run.Valid.band_count
#print axioms Run.Traced.missed
#print axioms Run.Traced.strand_interval
end SparsePenalty
