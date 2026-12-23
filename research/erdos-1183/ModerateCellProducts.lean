import LevelProductMain
import MaskInductionProducts

/-!
# Candidate products for one moderate cell

All selections below are subsets of the original ideals. A secondary
cut uses the cardinality of the projection to the moving order of the
central product. Its new factors are lifted back into the original
order before either activity or weight is measured.
-/

set_option autoImplicit false
namespace SumsetModerate.Cells
open Finset PilotTransfer WeightedPoset WeightedLevel LevelProduct MaskInduction
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [PartialOrder P]

def atLeaf (D : Finset (Finset P)) (p : Leaf P) :=
  D.filter fun I => p.cell.At I.card

def atSecondary (c : Cell P) (D : Finset (Finset P)) (p : Leaf ↥c.Q₀) :=
  D.filter fun I => p.cell.At (piece c.Q₀ I).card

omit [PartialOrder P] in
theorem mem_atLeaf {D : Finset (Finset P)} {p : Leaf P} {I : Finset P} :
    I ∈ atLeaf D p ↔ I ∈ D ∧ p.cell.At I.card := mem_filter

theorem mem_atSecondary {c : Cell P} {D : Finset (Finset P)} {p : Leaf ↥c.Q₀}
    {I : Finset P} : I ∈ atSecondary c D p ↔ I ∈ D ∧ p.cell.At (piece c.Q₀ I).card :=
  mem_filter

theorem extra_inside {c : Cell P} {p : Leaf P} (hp : p ∈ leaves c) :
    p.cell.H \ c.H ⊆ c.Q := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact Cell.mem_Q.mpr ⟨((leaves_charged c).toPartition.inside hp).whole_sub (p.cell.H_whole hx),hn⟩

theorem extra_free {c : Cell P} {p : Leaf P} :
    p.extra c ⊆ p.cell.H \ c.H :=
  fun _ hx => mem_sdiff.mpr ⟨(mem_Free.mp hx).1,free_not_mem hx⟩

theorem moving_inside {c : Cell P} {p : Leaf P} (hp : p ∈ leaves c) :
    p.cell.Q ⊆ c.Q := ((leaves_charged c).toPartition.inside hp).moving

theorem persistent_inside {c : Cell P} {p : Leaf P} (hp : p ∈ leaves c) :
    c.H ⊆ p.cell.H := ((leaves_charged c).toPartition.inside hp).persistent

variable {H : Candidate} {c : Cell H.carrier} {B₀ R₀ F Q : Finset H.carrier}
variable {D E : Finset (Finset H.carrier)} {I : Finset H.carrier}

theorem restrict_choice (h : Chosen H B₀ R₀ F Q D) (he : E ⊆ D) (hn : E.Nonempty) :
    Chosen H B₀ R₀ F Q E :=
  ⟨h.product,he.trans h.subset,hn,fun J hj => h.active J (he hj)⟩

/-- Any rows at the levels of one terminal leaf have its product. -/
theorem terminal_choice {p : Leaf H.carrier} (hp : p ∈ leaves c)
    (hd : D ⊆ ideals H.carrier) (hn : (atLeaf D p).Nonempty) :
    Chosen H (A H.carrier p.cell.lo) (B H.carrier p.cell.hi)
      p.cell.H p.cell.Q (atLeaf D p) := by
  refine ⟨Cell.terminal_product ((leaves_charged c).terminal p hp),?_,hn,?_⟩
  · intro J hj
    obtain ⟨hj,ht⟩ := mem_atLeaf.mp hj
    exact band_hull p.cell.bound (mem_band.mpr ⟨hd hj,ht⟩)
  exact fun J hj => Cell.H_active (mem_atLeaf.mp hj).2

/-- Reunite the remaining central assignments in the initial product. -/
theorem central_choice (hd : D ⊆ c.central) (hl : ∀ J ∈ D, c.At J.card) (hn : D.Nonempty) :
    Chosen H c.base c.ceiling c.H c.Q₀ D :=
  ⟨c.central_product,hd,hn,fun J hj => Cell.H_active (hl J hj)⟩

/-- A projection to the moving order retains the original active
level and lies in the original moving set. -/
theorem projected_active (h : Chosen H B₀ R₀ F Q D) (hi : I ∈ D) :
    spread (U Q (piece Q I).card) ⊆ U H.carrier I.card ∩ Q := by
  have hs := h.product.projection (h.part hi F) (h.part hi Q)
  rw [h.product.recover (h.subset hi), ← spread_piece_inter Q I, spread_card] at hs
  exact hs

theorem projected_cap (h : Chosen H B₀ R₀ F Q D) (hi : I ∈ D) :
    J F * J (U Q (piece Q I).card) ≤ J (U H.carrier I.card) := by
  rw [← J_spread]
  exact J_mul_le (h.product.apart.mono Subset.rfl (spread_subset _))
    (h.active I hi) ((projected_active h hi).trans inter_subset_left)

/-- Entry in an inner interval is sufficient for the original ideal
to lie in the composed interval. -/
theorem nested_interval {L R : Finset ↥Q} (h : LevelProduct.Factor B₀ R₀ F Q)
    (hi : I ∈ interval B₀ R₀) (hp : piece Q I ∈ interval L R) :
    I ∈ interval (B₀ ∪ spread L) (fill B₀ F (spread R)) := by
  obtain ⟨hd,hlo,hhi⟩ := mem_interval.mp hi
  obtain ⟨_,hl,hr⟩ := mem_interval.mp hp
  have hs := spread_le.mpr hl
  have hs' := spread_le.mpr hr
  rw [spread_piece_inter] at hs hs'
  refine mem_interval.mpr ⟨hd,union_subset hlo (hs.trans inter_subset_left),?_⟩
  intro x hx
  by_cases h0 : x ∈ B₀
  · exact mem_fill.mpr (.inl h0)
  rcases mem_union.mp ((h.gap x).mpr ⟨hhi hx,h0⟩) with hf | hq
  · exact mem_fill.mpr (.inr (.inl hf))
  exact mem_fill.mpr (.inr (.inr (hs' (mem_inter.mpr ⟨hx,hq⟩))))

theorem secondary_parallel (c : Cell P) (p : Leaf ↥c.Q₀) :
    Parallel c.H (spread p.cell.H) :=
  c.central_product.apart.mono Subset.rfl (spread_subset _)

/-- Secondary rows can be charged as a single product in the original
ambient poset. The additional persistent set is measured at the
projected level of each assigned ideal. -/
theorem secondary_choice {e : Cell ↥c.Q₀} {p : Leaf ↥c.Q₀} (hp : p ∈ leaves e)
    (hd : D ⊆ c.central) (hl : ∀ J ∈ D, c.At J.card)
    (hn : (atSecondary c D p).Nonempty) :
    Chosen H (c.base ∪ spread (A c.Q₀ p.cell.lo))
      (fill c.base c.H (spread (B c.Q₀ p.cell.hi)))
      (c.H ∪ spread p.cell.H) (spread p.cell.Q) (atSecondary c D p) := by
  have hs : atSecondary c D p ⊆ D := filter_subset _ _
  have h := central_choice (H := H) hd hl (hn.mono hs)
  refine ⟨c.central_product.compose (Cell.terminal_product
    ((leaves_charged e).terminal p hp)),?_,hn,?_⟩
  · intro J hj
    obtain ⟨hj,ht⟩ := mem_atSecondary.mp hj
    apply nested_interval (H := H) c.central_product (hd hj)
    exact band_hull p.cell.bound (mem_band.mpr
      ⟨mem_ideals.mpr (piece_down c.Q₀ (mem_ideals.mp (h.ideal hj))),ht⟩)
  · intro J hj
    obtain ⟨hj,ht⟩ := mem_atSecondary.mp hj
    exact union_subset (h.active J hj)
      ((spread_le.mpr (Cell.H_active ht)).trans ((projected_active h hj).trans inter_subset_left))

#print axioms terminal_choice
#print axioms central_choice
#print axioms projected_active
#print axioms projected_cap
#print axioms secondary_choice
end
end SumsetModerate.Cells
