import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# Finite systems of distinct representatives

This is the matching lemma used to cover a finite poset by at most
its width in chains. It is proved by splitting off a nonempty proper
set where Hall's inequality is tight, or assigning one representative
arbitrarily if no such set exists.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset
open scoped Classical

section Matching
variable {α β : Type*} [DecidableEq β] {I : Finset α}

private theorem combine {S : Finset α} {F : α → Finset β} (B : Finset β)
    {g h : α → β} (hg : ∀ i ∈ S, g i ∈ F i) (hginj : Set.InjOn g (S : Set α))
    (hgb : ∀ i ∈ S, g i ∈ B) (hh : ∀ i ∈ I \ S, h i ∈ F i \ B)
    (hhinj : Set.InjOn h (↑(I \ S) : Set α)) :
    ∃ f : α → β, (∀ i ∈ I, f i ∈ F i) ∧ Set.InjOn f (I : Set α) := by
  let f := fun i => if i ∈ S then g i else h i
  refine ⟨f,?_,?_⟩
  · intro i hi
    by_cases hsi : i ∈ S
    · rw [show f i = g i from if_pos hsi]
      exact hg i hsi
    rw [show f i = h i from if_neg hsi]
    exact (mem_sdiff.mp (hh i (mem_sdiff.mpr ⟨hi,hsi⟩))).1
  · intro i hi j hj he
    unfold f at he
    by_cases hsi : i ∈ S <;> by_cases hsj : j ∈ S
    · rw [if_pos hsi,if_pos hsj] at he
      exact hginj hsi hsj he
    · rw [if_pos hsi,if_neg hsj] at he
      have hgj := (mem_sdiff.mp (hh j (mem_sdiff.mpr ⟨hj,hsj⟩))).2
      exact False.elim (hgj (he ▸ hgb i hsi))
    · rw [if_neg hsi,if_pos hsj] at he
      have hgi := (mem_sdiff.mp (hh i (mem_sdiff.mpr ⟨hi,hsi⟩))).2
      exact False.elim (hgi (he.symm ▸ hgb j hsj))
    · rw [if_neg hsi,if_neg hsj] at he
      exact hhinj (mem_sdiff.mpr ⟨hi,hsi⟩) (mem_sdiff.mpr ⟨hj,hsj⟩) he

private theorem trim_available (F : α → Finset β) (B : Finset β) (S T : Finset α)
    (hs : ∀ i ∈ S, F i ⊆ B) :
    ((S ∪ T).biUnion F).card ≤ B.card + (T.biUnion fun i => F i \ B).card := by
  apply le_trans _ (card_union_le B _)
  apply card_le_card
  intro b hb
  obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hb
  rcases mem_union.mp hi with hi | hi
  · exact mem_union_left _ (hs i hi hb)
  by_cases h : b ∈ B
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hb,h⟩⟩)

/-- Hall's finite matching theorem on a specified finite set. -/
theorem matching [Nonempty β] (F : α → Finset β)
    (hall : ∀ S ⊆ I, S.card ≤ (S.biUnion F).card) :
    ∃ f : α → β, (∀ i ∈ I, f i ∈ F i) ∧ Set.InjOn f (I : Set α) := by
  induction I using Finset.strongInductionOn generalizing F with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp⟩
    by_cases tight : ∃ S ⊂ I, S.Nonempty ∧ S.card = (S.biUnion F).card
    · obtain ⟨S,hs,hn,hc⟩ := tight
      obtain ⟨g,hg,hg'⟩ := ih S hs F (fun T ht => hall T (ht.trans hs.1))
      have hlt : I \ S ⊂ I := by
        obtain ⟨i,hi⟩ := hn
        exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hs.1 hi))).2 hi⟩
      have ht : ∀ T ⊆ I \ S, T.card ≤ (T.biUnion fun i => F i \ S.biUnion F).card := by
        intro T ht
        have hd : Disjoint S T :=
          disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (ht h₂)).2 h₁)
        have h := (hall (S ∪ T) (union_subset hs.1 (ht.trans sdiff_subset))).trans
          (trim_available F (S.biUnion F) S T (fun i hi _ h => mem_biUnion.mpr ⟨i,hi,h⟩))
        rw [card_union_of_disjoint hd,hc] at h
        exact Nat.le_of_add_le_add_left h
      obtain ⟨h,hh,hh'⟩ := ih (I \ S) hlt _ ht
      exact combine (S.biUnion F) hg hg' (fun i hi => mem_biUnion.mpr ⟨i,hi,hg i hi⟩) hh hh'
    obtain ⟨i,hi⟩ := hne
    obtain ⟨v,hv⟩ : (F i).Nonempty := by
      have hs := hall {i} (singleton_subset_iff.mpr hi)
      rw [card_singleton,singleton_biUnion] at hs
      exact card_pos.mp hs
    have hlt : I \ {i} ⊂ I := ⟨sdiff_subset,fun h =>
      (mem_sdiff.mp (h hi)).2 (mem_singleton_self _)⟩
    have ht : ∀ T ⊆ I \ {i}, T.card ≤ (T.biUnion fun j => F j \ {v}).card := by
      intro T ht
      rcases T.eq_empty_or_nonempty with rfl | hn
      · simp
      have hs : T ⊂ I := ⟨ht.trans hlt.1,fun h => hlt.2 (h.trans ht)⟩
      have hstrict := lt_of_le_of_ne (hall T hs.1) (fun he => tight ⟨T,hs,hn,he⟩)
      have hc := trim_available F {v} ∅ T (by simp)
      rw [empty_union, card_singleton] at hc
      omega
    obtain ⟨h,hh,hh'⟩ := ih (I \ {i}) hlt _ ht
    refine combine (S := {i}) (g := fun _ => v) {v} ?_ ?_ (fun _ _ => mem_singleton_self v) hh hh'
    · intro j hj
      rwa [mem_singleton.mp hj]
    · intro x hx y hy _
      exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm

end Matching
#print axioms matching
end ShortFactor
