import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log

/-!
# Doubling steps for short factors

The combinatorial core of the support count in Section 4. Pointwise sums
of finite sets of naturals represent supports, and the carrier itself may
be an arbitrary finite set of integers. A maximal family satisfying the
doubling inequality suffices in place of a specified greedy order. No
bound on the diameter or the gaps of the carrier is used.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset
open scoped Pointwise
noncomputable section

variable {ι : Type*} {E : ι → Finset ℕ} {I J : Finset ι}

/-- Place the unshifted natural support on the integer carrier. -/
def translate (a : ℤ) (S : Finset ℕ) : Finset ℤ := S.image fun v : ℕ => a + (v : ℤ)

@[simp] theorem translate_card (a : ℤ) (S : Finset ℕ) :
    (translate a S).card = S.card := by
  unfold translate
  apply card_image_of_injective
  intro x y h
  exact_mod_cast add_left_cancel h

/-- A description of any entry uses two carrier points. -/
def entries (A : Finset ℤ) : Finset ℕ :=
  (A ×ˢ A).image fun p => (p.1 - p.2).toNat

theorem entries_card (A : Finset ℤ) : (entries A).card ≤ A.card ^ 2 := by
  simpa only [entries, sq, card_product] using
    (card_image_le (s := A ×ˢ A) (f := fun p => (p.1 - p.2).toNat))


/-- Once a subsum has been chosen, only differences of its entries are needed. -/
def offsets (T : Finset ℕ) : Finset ℕ :=
  (T ×ˢ T).image fun p => p.1 - p.2

theorem offsets_card (T : Finset ℕ) : (offsets T).card ≤ T.card ^ 2 := by
  simpa only [offsets, sq, card_product] using
    (card_image_le (s := T ×ˢ T) (f := fun p => p.1 - p.2))

theorem zero_sum (h0 : ∀ i ∈ I, 0 ∈ E i) : 0 ∈ ∑ i ∈ I, E i := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero_mem_zero
  | @insert a I ha ih =>
    rw [sum_insert ha]
    exact mem_add.mpr ⟨0, h0 a (mem_insert_self _ _), 0,
      ih (fun i hi => h0 i (mem_insert_of_mem hi)), rfl⟩

theorem subset_sum (h0 : ∀ i ∈ I, 0 ∈ E i) (hJ : J ⊆ I) :
    (∑ i ∈ J, E i) ⊆ ∑ i ∈ I, E i := by
  classical
  rw [← sum_sdiff hJ]
  exact subset_add_right _ (zero_sum fun i hi => h0 i (mem_sdiff.mp hi).1)

theorem factor_subset_sum (h0 : ∀ i ∈ I, 0 ∈ E i) {i : ι} (hi : i ∈ I) :
    E i ⊆ ∑ j ∈ I, E j := by
  simpa only [sum_singleton] using subset_sum h0 (singleton_subset_iff.mpr hi)

theorem contains_entries {A : Finset ℤ} {a : ℤ} {S : Finset ℕ}
    (h0 : 0 ∈ S) (hA : translate a S ⊆ A) :
    a ∈ A ∧ S ⊆ entries A := by
  have ha : a ∈ A := by
    apply hA
    exact mem_image.mpr ⟨0, h0, by simp⟩
  refine ⟨ha, ?_⟩
  intro v hv
  have hav : a + (v : ℤ) ∈ A := hA (mem_image.mpr ⟨v,hv,rfl⟩)
  exact mem_image.mpr ⟨(a + (v : ℤ), a), mem_product.mpr ⟨hav, ha⟩, by simp⟩

private theorem doubling {T F : Finset ℕ} {v : ℕ}
    (h0 : 0 ∈ F) (hv : v ∈ F) (ho : v ∉ offsets T) :
    2 * T.card ≤ (F + T).card := by
  let U := T.image (fun t => v+t)
  have hu : U.card = T.card :=
    card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hd : Disjoint T U := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact ho (mem_image.mpr ⟨(v+y,y), mem_product.mpr ⟨hx,hy⟩, Nat.add_sub_cancel _ _⟩)
  have hs : T ∪ U ⊆ F + T := by
    refine union_subset (subset_add_right _ h0) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact add_mem_add hv hy
  simpa only [card_union_of_disjoint hd, hu, Nat.two_mul] using card_le_card hs

/-- At most floor(log₂ m) selected factors determine a palette of at most m²
offsets containing all entries of the remaining factors. -/
theorem reduce (h0 : ∀ i ∈ I, 0 ∈ E i) :
    ∃ J ⊆ I, J.card ≤ Nat.log 2 (∑ i ∈ I, E i).card ∧
      ∀ i ∈ I, i ∉ J → E i ⊆ offsets (∑ j ∈ J, E j) := by
  classical
  let good := I.powerset.filter fun J => 2 ^ J.card ≤ (∑ i ∈ J, E i).card
  have hne : good.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    rw [card_empty, pow_zero, sum_empty]
    exact card_pos.mpr ⟨0,zero_mem_zero⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image good card hne
  obtain ⟨hi,hg⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hi
  refine ⟨J,hsub,Nat.le_log_of_pow_le (by decide)
    (hg.trans (card_le_card (subset_sum h0 hsub))), ?_⟩
  intro i hiI hiJ v hv
  by_contra ho
  have hadd : insert i J ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hiI hsub), ?_⟩
    rw [card_insert_of_notMem hiJ, pow_succ', sum_insert hiJ]
    exact (Nat.mul_le_mul_left 2 hg).trans (doubling (h0 i hiI) hv ho)
  have hbad := hmax _ hadd
  rw [card_insert_of_notMem hiJ] at hbad
  exact Nat.not_succ_le_self _ hbad

end
end CarrierCount

#print axioms CarrierCount.reduce
