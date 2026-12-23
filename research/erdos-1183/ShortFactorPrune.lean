import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-!
# Restricting a sum of short factors to a small palette

The factors are arbitrary finite sets of natural numbers containing
zero. We use the pointwise sum of finsets to keep only distinct totals.

Delete a factor containing the largest entry v. If there are u distinct
entries across the current factors, the support loses at least u − 1
sums. In fact the translate by v of the smaller support is disjoint from
the other u − 1 entries, all of which are individually attainable.

This gives the first reduction in the progression lemma of Section 4.
There is no bound on the sizes of the entries.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset
open scoped Pointwise

variable {ι : Type*} {I J : Finset ι} {E : ι → Finset ℕ}

/-- Any choice of one entry per factor gives an element of the support. -/
theorem select_sum (f : ι → ℕ) (hf : ∀ i ∈ I, f i ∈ E i) :
    (∑ i ∈ I, f i) ∈ ∑ i ∈ I, E i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact Finset.zero_mem_zero
  | @insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact add_mem_add (hf _ (mem_insert_self i I)) (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem zero_sum (hz : ∀ i ∈ I, 0 ∈ E i) : 0 ∈ ∑ i ∈ I, E i := by
  simpa using select_sum (I := I) (E := E) (fun _ => 0) hz

theorem support_mono (hz : ∀ i ∈ I, 0 ∈ E i) (hs : J ⊆ I) :
    (∑ i ∈ J, E i) ⊆ ∑ i ∈ I, E i := by
  classical
  have h := zero_sum (I := I \ J) (E := E) (fun i hi => hz _ (sdiff_subset hi))
  rw [← sum_sdiff hs (f := E)]
  exact subset_add_right _ h

theorem palette_subset (hz : ∀ i ∈ I, 0 ∈ E i) :
    I.biUnion E ⊆ ∑ i ∈ I, E i := by
  intro v hv
  obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
  exact support_mono hz (singleton_subset_iff.mpr hi) (by simpa using hv)

/-- The largest entry supplies a disjoint translate of the remaining support. -/
theorem drop_max [DecidableEq ι] (hz : ∀ i ∈ I, 0 ∈ E i)
    {i : ι} (hi : i ∈ I) {v : ℕ} (hv : v ∈ E i)
    (hmax : ∀ u ∈ I.biUnion E, u ≤ v) :
    (∑ j ∈ I.erase i, E j).card + ((I.biUnion E).card - 1)
      ≤ (∑ j ∈ I, E j).card := by
  let A := ∑ j ∈ I.erase i, E j
  let U := I.biUnion E
  let f := fun x : ℕ => v + x
  have hi' : v ∈ U := mem_biUnion.mpr ⟨i, hi, hv⟩
  have hs : A.image f ⊆ ∑ j ∈ I, E j := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [← add_sum_erase I E hi]
    exact add_mem_add hv hy
  have hd : Disjoint (A.image f) (U.erase v) := by
    refine disjoint_left.mpr ?_
    intro x hx ht
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    obtain ⟨hne, hu⟩ := mem_erase.mp ht
    have hh := hmax _ hu
    unfold f at hne hh
    omega
  have hu : U.erase v ⊆ ∑ j ∈ I, E j := (erase_subset _ _).trans (palette_subset hz)
  have h := card_le_card (union_subset hs hu)
  rw [card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ he =>
    Nat.add_left_cancel he), card_erase_of_mem hi'] at h
  exact h

/-- Break off factors while more than t different entries remain.
Each deletion is paid for by t distinct sums. -/
theorem prune (hz : ∀ i ∈ I, 0 ∈ E i) (t : ℕ) :
    ∃ J ⊆ I, (J.biUnion E).card ≤ t ∧
      t * (I.card - J.card) + (∑ i ∈ J, E i).card ≤ (∑ i ∈ I, E i).card := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases h : (I.biUnion E).card ≤ t
    · exact ⟨I, Subset.rfl, h, by simp⟩
    have hne : (I.biUnion E).Nonempty :=
      card_pos.mp (lt_of_le_of_lt (Nat.zero_le t) (lt_of_not_ge h))
    obtain ⟨i, hi, hv⟩ := mem_biUnion.mp (max'_mem _ hne)
    have hs := drop_max hz hi hv (fun _ hu => le_max' _ _ hu)
    obtain ⟨J, hj, hc, hb⟩ := ih (I.erase i) (erase_ssubset hi)
      (fun j hj => hz _ (mem_of_mem_erase hj))
    have hcard : I.card - J.card = (I.erase i).card - J.card + 1 := by
      have := card_le_card hj
      have := card_erase_of_mem hi
      have := card_pos.mpr (show I.Nonempty from ⟨i, hi⟩)
      omega
    refine ⟨J, hj.trans (erase_subset _ _), hc, ?_⟩
    rw [hcard, Nat.mul_succ]
    omega

#print axioms drop_max
#print axioms prune
end ShortFactor
