import ShortFactor
import CarrierCountTests
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# From the first two carrier tests to truncated sums

A family of factors whose translated sums occur in the available set
has total excess below η X when the first two tests are passed and
the factors satisfy the size bounds. The truncation theorem removes
both the count bound and the restriction on individual sizes by
allowing only a bounded contribution from each factor.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset
open scoped Pointwise

section Selection
variable {ι : Type*} {I : Finset ι} {E : ι → Finset ℕ}

/-- Every pointwise sum is the sum of a choice in each factor. -/
theorem realize {x : ℕ} (hx : x ∈ ∑ i ∈ I, E i) :
    ∃ f : ι → ℕ, (∀ i ∈ I, f i ∈ E i) ∧ x = ∑ i ∈ I, f i := by
  classical
  induction I using Finset.induction_on generalizing x with
  | empty =>
    rw [sum_empty, mem_zero] at hx
    exact ⟨fun _ => 0, by simp, by simpa using hx⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hx
    obtain ⟨v,hv,t,ht,rfl⟩ := mem_add.mp hx
    obtain ⟨f,hf,rfl⟩ := ih ht
    let g := fun j => if j = i then v else f j
    have hg (j) (hj : j ∈ I) : g j = f j := if_neg (fun h : j = i => hi (h ▸ hj))
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [g] using hv
      · rw [hg j hj]
        exact hf j hj
    · rw [sum_insert hi, show g i = v from if_pos rfl, sum_congr rfl hg]

/-- Retain zero and a prescribed number of positive entries, up to L. -/
theorem trim {A : Finset ℕ} (hz : 0 ∈ A) (L : ℕ) :
    ∃ B ⊆ A, 0 ∈ B ∧ B.card = min (A.card-1) L + 1 := by
  have hh : min (A.card-1) L ≤ (A.erase 0).card := by
    rw [card_erase_of_mem hz]
    exact min_le_left _ _
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq hh
  have hn : 0 ∉ B := fun h => notMem_erase _ _ (hb h)
  exact ⟨insert 0 B, insert_subset hz (hb.trans (erase_subset _ _)), mem_insert_self _ _,
    by rw [card_insert_of_notMem hn, hc]⟩

/-- At most X indices suffice to realize the total if it is small
or to retain at least X units if the total is large. -/
theorem restrict_indices (I : Finset ι) (f : ι → ℕ) (X : ℕ) :
    ∃ J ⊆ I, J.card ≤ X ∧ min X (∑ i ∈ I, f i) ≤ ∑ i ∈ J, f i := by
  classical
  let P := I.filter (fun i => 0 < f i)
  have hp : P ⊆ I := filter_subset _ _
  by_cases hc : P.card ≤ X
  · refine ⟨P,hp,hc,?_⟩
    have he : (∑ i ∈ P, f i) = ∑ i ∈ I, f i := by
      apply sum_subset hp
      intro i hi hn
      exact Nat.eq_zero_of_not_pos (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    rw [he]
    exact min_le_right _ _
  obtain ⟨J,hj,hj'⟩ := exists_subset_card_eq (lt_of_not_ge hc).le
  refine ⟨J,hj.trans hp,hj'.le, (min_le_left _ _).trans ?_⟩
  calc
    X = ∑ _ ∈ J, 1 := by simp [hj']
    _ ≤ _ := sum_le_sum fun i hi => (mem_filter.mp (hj hi)).2

end Selection

variable {ι : Type} {I : Finset ι} {E : ι → Finset ℕ}
variable {X H M ℓ r : ℕ} {Y : Finset ℤ} {u : ℤ} {η : ℝ}

/-- If a translated sum passes both tests then its excess is small.
The two upper cutoffs may be decreased and the forbidden length may
be shortened. -/
theorem tests_bound (hη : 0 < η) (ht : (32/η)^5 ≤ (X : ℝ))
    (hH : (H : ℝ) ≤ (X : ℝ) ^ (1/50 : ℝ))
    (hM : (M : ℝ) ≤ (X : ℝ) ^ (26/25 : ℝ))
    (hℓ : ℓ ≤ ⌈η * X / 2⌉₊)
    (hsafe : ¬ CarrierCount.Failure X H M ℓ r Y)
    (hi : I.card ≤ X) (hz : ∀ i ∈ I, 0 ∈ E i) (hh : ∀ i ∈ I, (E i).card ≤ H)
    (hy : ∀ x ∈ ∑ i ∈ I, E i, u + (x : ℤ) ∈ Y) :
    (excess I E : ℝ) < η * X := by
  have hm : (∑ i ∈ I, E i).card ≤ M := by
    by_contra h
    apply hsafe
    refine Or.inr (Or.inl ⟨CarrierCount.translate u (∑ i ∈ I, E i), ?_, ?_,
      ⟨ι,I,E,u,hi,fun i h => ⟨hz i h,hh i h⟩,rfl⟩⟩)
    · intro y he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact hy x hx
    · rw [CarrierCount.translate_card]
      exact lt_of_not_ge h
  by_contra he
  obtain ⟨b,d,L,hd,hL,ha⟩ := translated (Nat.cast_nonneg X) hη ht hz
    (fun i h => (Nat.cast_le.mpr (hh i h)).trans hH) ((Nat.cast_le.mpr hm).trans hM)
    (le_of_not_gt he) hy
  have hlen : ℓ ≤ L := hℓ.trans (Nat.ceil_le.mpr hL)
  apply hsafe
  refine Or.inl ⟨CarrierCount.progression b d ℓ, ?_, ⟨b,d,hd,rfl⟩⟩
  intro y he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  exact ha j ((mem_range.mp hj).trans_le hlen)

/-- Arbitrarily many factors of unrestricted size are allowed.
First truncate each one after H−1 positive entries, then take at most
X factors to witness failure of a test if the truncated sum is large. -/
theorem truncated (hη : 0 < η) (hη' : η ≤ 1) (ht : (32/η)^5 ≤ (X : ℝ))
    (hH : (H : ℝ) ≤ (X : ℝ) ^ (1/50 : ℝ))
    (hM : (M : ℝ) ≤ (X : ℝ) ^ (26/25 : ℝ))
    (hℓ : ℓ ≤ ⌈η * X / 2⌉₊)
    (hsafe : ¬ CarrierCount.Failure X H M ℓ r Y)
    (hz : ∀ i ∈ I, 0 ∈ E i) (hy : ∀ x ∈ ∑ i ∈ I, E i, u + (x : ℤ) ∈ Y) :
    ((∑ i ∈ I, min ((E i).card-1) (H-1) : ℕ) : ℝ) < η * X := by
  classical
  have hX : 0 < (X : ℝ) := lt_of_lt_of_le (by positivity) ht
  by_cases h0 : H = 0
  · simpa [h0] using mul_pos hη hX
  let f := fun i => min ((E i).card-1) (H-1)
  obtain ⟨J,hj,hc,hs⟩ := restrict_indices I f X
  choose! B hB using fun i (h : i ∈ J) => trim (hz i (hj h)) (H-1)
  have hb : ∀ i ∈ J, (B i).card ≤ H := by
    intro i h
    rw [(hB i h).2.2]
    omega
  have hy' : ∀ x ∈ ∑ i ∈ J, B i, u + (x : ℤ) ∈ Y := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := realize hx
    exact hy _ (support_mono hz hj (select_sum g (fun i h => (hB i h).1 (hg i h))))
  have ht' := tests_bound hη ht hH hM hℓ hsafe hc (fun i h => (hB i h).2.1) hb hy'
  have he : excess J B = ∑ i ∈ J, f i := by
    apply sum_congr rfl
    intro i h
    rw [(hB i h).2.2, Nat.add_sub_cancel]
  rw [he] at ht'
  have hmin : (min X (∑ i ∈ I, f i) : ℕ) < (η * X : ℝ) :=
    lt_of_le_of_lt (Nat.cast_le.mpr hs) ht'
  rw [Nat.cast_min] at hmin
  have hle : η * X ≤ (X : ℝ) := mul_le_of_le_one_left hX.le hη'
  exact (min_lt_iff.mp hmin).resolve_left (not_lt_of_ge hle)

/-- The integer truncation estimate at the cutoffs of the local lemma. -/
theorem truncation (hη : 0 < η) (hη' : η ≤ 1) (ht : (32/η)^5 ≤ (X : ℝ))
    (hsafe : ¬ CarrierCount.Failure X ⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊
      ⌊(X : ℝ) ^ (26/25 : ℝ)⌋₊ ⌈η * X / 2⌉₊ r Y)
    (hz : ∀ i ∈ I, 0 ∈ E i) (hy : ∀ x ∈ ∑ i ∈ I, E i, u + (x : ℤ) ∈ Y) :
    (∑ i ∈ I, min ((E i).card-1) (⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊-1)) ≤ ⌊η * X⌋₊ :=
  Nat.le_floor (truncated hη hη' ht (Nat.floor_le (by positivity))
    (Nat.floor_le (by positivity)) le_rfl hsafe hz hy).le

#print axioms tests_bound
#print axioms truncated
#print axioms truncation
end ShortFactor
