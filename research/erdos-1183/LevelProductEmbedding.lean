import LevelProductSupport

/-!
# Restriction, downward extension and convex choices

Every induced order embeds by downward extension into the whole ideal
lattice. The proof also gives monotonicity of width between two induced
orders. For a convex choice of atoms there is a single fixed included
ideal, so any ideal of those atoms contributes its unaltered weight
on top of a common shift. In particular every subset sum of an antichain
is realized with that shift.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel WeightedDeletion
open scoped Classical

variable {P : Type} [PartialOrder P] {V W I K : Finset P}

theorem local_image (W : Finset P) : localIdeals W = (ideals W).image spread := by
  ext I
  constructor
  · intro hi
    exact mem_image.mpr ⟨piece W I,local_piece hi, spread_piece (mem_local.mp hi).1⟩
  · intro h
    obtain ⟨C,hc,rfl⟩ := mem_image.mp h
    exact spread_local hc

theorem local_width (W : Finset P) : width (localIdeals W) = width (ideals W) := by
  rw [local_image]
  exact width_image _ _ (fun _ _ => spread_le)

theorem induced_width (hw : W ⊆ V) : width (ideals W) ≤ width (ideals V) := by
  rw [← local_width,← local_width]
  apply width_le.mpr
  intro S hs ha
  have hsub : S.image (extend V) ⊆ localIdeals V := by
    intro X hx
    obtain ⟨I,_,rfl⟩ := mem_image.mp hx
    exact extend_local _ _
  have hinj : Set.InjOn (extend V) (S : Set (Finset P)) := by
    intro I hi K hk he
    exact Subset.antisymm ((extend_le hw (hs hi) (hs hk)).mp (le_of_eq he))
      ((extend_le hw (hs hk) (hs hi)).mp (ge_of_eq he))
  have hanti : Anti (S.image (extend V)) := by
    intro X hx Y hy he
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨K,hk,rfl⟩ := mem_image.mp hy
    exact congrArg (extend V) (ha I hi K hk ((extend_le hw (hs hi) (hs hk)).mp he))
  rw [← card_image_of_injOn hinj]
  exact le_width hsub hanti

variable [Fintype P]

theorem local_univ : localIdeals (univ : Finset P) = ideals P := by
  ext I
  rw [mem_local,mem_ideals]
  exact ⟨fun h _ _ hy hxy => h.2 (mem_univ _) hy hxy,
    fun h => ⟨subset_univ _,fun _ _ _ hy hxy => h hy hxy⟩⟩

theorem width_le_ambient (W : Finset P) : width (ideals W) ≤ width (ideals P) := by
  have h := induced_width (subset_univ W)
  rwa [← local_width univ,local_univ] at h

theorem extend_ideal (I : Finset P) : extend univ I ∈ ideals P := by
  rw [← local_univ]
  exact extend_local _ _

theorem extend_piece {C : Finset ↥W} (hc : C ∈ ideals W) :
    piece W (extend univ (spread C)) = C := by
  ext p
  have he := extend_restrict (subset_univ W) (spread_local hc)
  rw [mem_piece,← spread_at p]
  calc
    _ ↔ p.val ∈ extend univ (spread C) ∩ W := by rw [mem_inter,and_iff_left p.property]
    _ ↔ _ := by rw [he]

def idealEmbedding (W : Finset P) : ↥(ideals W) ↪o ↥(ideals P) where
  toFun := fun C => ⟨extend univ (spread C.val),extend_ideal _⟩
  inj' := by
    intro C D he
    have h := congrArg (fun I : ↥(ideals P) => piece W I.val) he
    change piece W (extend univ (spread C.val)) = piece W (extend univ (spread D.val)) at h
    rw [extend_piece C.property,extend_piece D.property] at h
    exact Subtype.ext h
  map_rel_iff' := by
    intro C D
    exact (extend_le (subset_univ W) (spread_local C.property)
      (spread_local D.property)).trans spread_le

theorem convex_choice (hv : OrderConvex W) (hi : I ∈ localIdeals W) :
    Pre univ W ∪ I ∈ ideals P := by
  have h := central_local hv (subset_univ W) hi (local_empty _)
  simpa [fill,local_univ] using h

theorem convex_gap_iff :
    OrderConvex W ↔ ∃ L ∈ ideals P, ∃ R ∈ ideals P, L ⊆ R ∧ IsGap L R W := by
  constructor
  · intro hv
    let L := Pre univ W
    have hL : L ∈ ideals P := by simpa [L] using convex_choice hv (local_empty W)
    refine ⟨L,hL,L ∪ W,convex_choice hv (local_full W),subset_union_left,?_⟩
    intro x
    rw [mem_union]
    constructor
    · intro hx
      exact ⟨.inr hx,fun h => (mem_Pre.mp h).2.1 hx⟩
    · exact fun h => h.1.resolve_left h.2
  · rintro ⟨L,hL,R,hR,_,hw⟩
    exact convex_gap hL hR hw

theorem convex_shift (_hv : OrderConvex W) (hi : I ∈ localIdeals W)
    (a : P → ℕ) (s : ℤ) :
    rank s a (Pre univ W ∪ I) = rank s a (Pre univ W) + mass a I := by
  have hdis : Disjoint (Pre univ W) I :=
    disjoint_left.mpr (fun _ hx hy => (mem_Pre.mp hx).2.1 ((mem_local.mp hi).1 hy))
  unfold rank mass
  rw [sum_union hdis,Int.natCast_add,add_assoc]

theorem antichain_sums (ha : ∀ x ∈ W, ∀ y ∈ W, x ≤ y → x = y) (a : P → ℕ) (s : ℤ) :
    ∃ v : ℤ, ∀ I ⊆ W, v + mass a I ∈ (ideals P).image (rank s a) := by
  have hv : OrderConvex W := by
    intro x y z hx hz hxy hyz
    have he := ha x hx z hz (hxy.trans hyz)
    subst z
    rwa [le_antisymm hyz hxy]
  refine ⟨rank s a (Pre univ W),?_⟩
  intro I hi
  have hl : I ∈ localIdeals W := by
    refine mem_local.mpr ⟨hi,?_⟩
    intro x y hx hy hxy
    rwa [ha x hx y (hi hy) hxy]
  exact mem_image.mpr ⟨_,convex_choice hv hl,convex_shift hv hl a s⟩

#print axioms idealEmbedding
#print axioms induced_width
#print axioms width_le_ambient
#print axioms convex_gap_iff
#print axioms convex_shift
#print axioms antichain_sums

end LevelProduct
