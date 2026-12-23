import WeightedPoset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Width of subfamilies of a finite power set

The width used in single-rank deletion is the maximum cardinality of
an inclusion antichain. It is monotone for subfamilies, unchanged by a
block representation, and bounds the multiplicity of every weighted
rank for arbitrary positive integral weights.
-/

set_option autoImplicit false

namespace WeightedDeletion
open Finset WeightedPoset

variable {P Q : Type}

/-- Comparability of two members of an antichain forces equality. -/
def Anti (C : Finset (Finset P)) : Prop :=
  ∀ I ∈ C, ∀ J ∈ C, I ⊆ J → I = J

/-- Empty families have width zero. -/
noncomputable def width (F : Finset (Finset P)) : ℕ := by
  classical
  exact (F.powerset.filter Anti).sup Finset.card

theorem width_le {F : Finset (Finset P)} {b : ℕ} :
    width F ≤ b ↔ ∀ C ⊆ F, Anti C → C.card ≤ b := by
  classical
  simp only [width, Finset.sup_le_iff, mem_filter, mem_powerset, and_imp]

theorem le_width {F C : Finset (Finset P)} (h : C ⊆ F) (ha : Anti C) :
    C.card ≤ width F := width_le.mp le_rfl C h ha

theorem width_mono {F G : Finset (Finset P)} (h : F ⊆ G) :
    width F ≤ width G :=
  width_le.mpr (fun _ hc ha => le_width (hc.trans h) ha)

theorem width_pos {F : Finset (Finset P)} (h : F.Nonempty) : 1 ≤ width F := by
  obtain ⟨I, hi⟩ := h
  have ha : Anti ({I} : Finset (Finset P)) := by simp [Anti]
  simpa only [card_singleton] using le_width (singleton_subset_iff.mpr hi) ha

/-- Any map preserving and reflecting inclusion preserves the width. -/
theorem width_image [DecidableEq Q] (F : Finset (Finset P)) (f : Finset P → Finset Q)
    (hf : ∀ I J, f I ⊆ f J ↔ I ⊆ J) : width (F.image f) = width F := by
  apply le_antisymm
  · apply width_le.mpr
    intro C hc ha
    let D := F.filter (fun I => f I ∈ C)
    have hd : Anti D := by
      intro I hi J hj hij
      have he := ha _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((hf _ _).mpr hij)
      exact Subset.antisymm hij ((hf _ _).mp (ge_of_eq he))
    have hs : C ⊆ D.image f := by
      intro K hk
      obtain ⟨I, hi, rfl⟩ := mem_image.mp (hc hk)
      exact mem_image_of_mem f (mem_filter.mpr ⟨hi, hk⟩)
    exact (card_le_card hs).trans (card_image_le.trans (le_width (filter_subset _ _) hd))
  · apply width_le.mpr
    intro C hc ha
    have hinj : Function.Injective f := by
      intro I J he
      exact Subset.antisymm ((hf _ _).mp (le_of_eq he)) ((hf _ _).mp (ge_of_eq he))
    have hd : Anti (C.image f) := by
      intro S hs T ht hst
      obtain ⟨I, hi, rfl⟩ := mem_image.mp hs
      obtain ⟨J, hj, rfl⟩ := mem_image.mp ht
      exact congrArg f (ha _ hi _ hj ((hf _ _).mp hst))
    rw [← card_image_of_injective C hinj]
    exact le_width (image_subset_image hc) hd

theorem width_family [PartialOrder P] [Fintype P] [DecidableEq Q] (D : Blocks P Q) :
    width D.family = width (ideals P) :=
  width_image _ D.put (fun _ _ => D.put_subset)

/-- The usual levels are antichains even inside any subfamily. -/
theorem card_anti {C : Finset (Finset P)} {t : ℕ} (h : ∀ I ∈ C, I.card = t) : Anti C := by
  intro I hi J hj hij
  exact eq_of_subset_of_card_le hij ((h J hj).trans (h I hi).symm).le

/-- Strictly positive weights exclude comparable ties. -/
theorem rank_anti (a : P → ℕ) (ha : ∀ p, 0 < a p) (s z : ℤ)
    {C : Finset (Finset P)} (h : ∀ I ∈ C, rank s a I = z) : Anti C := by
  intro I hi J hj hij
  apply Subset.antisymm hij
  by_contra hn
  have hlt := mass_strict a ha (show I ⊂ J from ⟨hij, hn⟩)
  have he := (h I hi).trans (h J hj).symm
  unfold rank at he
  omega

theorem rank_multiplicity (F : Finset (Finset P)) (a : P → ℕ)
    (ha : ∀ p, 0 < a p) (s z : ℤ) :
    (F.filter fun I => rank s a I = z).card ≤ width F :=
  le_width (filter_subset _ _) (rank_anti a ha s z (fun _ hi => (mem_filter.mp hi).2))

#print axioms width_le
#print axioms width_mono
#print axioms width_family
#print axioms rank_multiplicity

end WeightedDeletion
