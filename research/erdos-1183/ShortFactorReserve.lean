import ShortFactorPrune
import WeightedReservoirExtension

/-!
# Disjoint reservations by processing one value at a time

Fix R. For each positive value still appearing in at least R remaining
factors, take exactly R such factors for that value. Otherwise discard
all the factors in which that value still occurs. Either action costs
at most R factors. At the end every positive entry in a surviving
factor has a reserve. All sums of at most R copies of each reserved
value remain available independently of the surviving factors.

The theorem select_factors combines this argument with the deletion
of maximum entries. These are the combinatorial inputs to the
short-factor progression lemma of Section 4.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset
open scoped Pointwise
open WeightedReservoir (sums mem_sums)
variable {ι : Type*} {I : Finset ι} {E : ι → Finset ℕ}

/-- Realize any number of copies of a common value. -/
theorem copies (hz : ∀ i ∈ I, 0 ∈ E i) {v : ℕ} (hv : ∀ i ∈ I, v ∈ E i)
    {k : ℕ} (hk : k ≤ I.card) : k * v ∈ ∑ i ∈ I, E i := by
  obtain ⟨J, hj, hc⟩ := exists_subset_card_eq hk
  have h := select_sum (I := J) (E := E) (fun _ => v) (fun i hi => hv i (hj hi))
  rw [sum_const, hc, nsmul_eq_mul] at h
  exact support_mono hz hj h

private theorem reserve_one [DecidableEq ι] (hz : ∀ i ∈ I, 0 ∈ E i) (R v : ℕ) :
    ∃ B ⊆ I, B.card ≤ R ∧ ∃ Q ⊆ ({v} : Finset ℕ),
      (∀ i ∈ I \ B, v ∈ E i → v ∈ Q) ∧ sums Q R ⊆ ∑ i ∈ B, E i := by
  let A := I.filter (fun i => v ∈ E i)
  have hsub : A ⊆ I := filter_subset _ _
  by_cases h : R ≤ A.card
  · obtain ⟨B, hb, hc⟩ := exists_subset_card_eq h
    refine ⟨B, hb.trans hsub, hc.le, {v}, Subset.rfl, fun _ _ _ => mem_singleton_self _, ?_⟩
    intro n hn
    obtain ⟨f, hf, rfl⟩ := mem_sums.mp hn
    rw [sum_singleton]
    exact copies (fun i hi => hz _ (hsub (hb hi)))
      (fun i hi => (mem_filter.mp (hb hi)).2) (by rw [hc]; exact hf v (mem_singleton_self _))
  · refine ⟨A, hsub, (lt_of_not_ge h).le, ∅, empty_subset _, ?_, ?_⟩
    · intro i hi hv
      obtain ⟨hi', hni⟩ := mem_sdiff.mp hi
      exact False.elim (hni (mem_filter.mpr ⟨hi', hv⟩))
    · intro n hn
      obtain ⟨f, _, rfl⟩ := mem_sums.mp hn
      rw [sum_empty]
      exact zero_sum (fun i hi => hz _ (hsub hi))

private theorem split_sum {W Q : Finset ℕ} (hd : Disjoint W Q) {R n : ℕ}
    (hn : n ∈ sums (W ∪ Q) R) :
    ∃ a ∈ sums W R, ∃ b ∈ sums Q R, n = a + b := by
  obtain ⟨f,hf,rfl⟩ := mem_sums.mp hn
  refine ⟨_, mem_sums.mpr ⟨f,fun v hv => hf v (mem_union_left _ hv),rfl⟩,
    _, mem_sums.mpr ⟨f,fun v hv => hf v (mem_union_right _ hv),rfl⟩,?_⟩
  exact sum_union hd

/-- Process all the values in P. The set W consists of the values
with R separate supporting factors, all outside J. -/
theorem reserve (hz : ∀ i ∈ I, 0 ∈ E i) (R : ℕ) (P : Finset ℕ) :
    ∃ J ⊆ I, ∃ W ⊆ P, I.card - J.card ≤ P.card * R ∧
      (∀ i ∈ J, ∀ v ∈ E i, v ∈ P → v ∈ W) ∧
      (∀ a ∈ sums W R, ∀ b ∈ ∑ i ∈ J, E i, a + b ∈ ∑ i ∈ I, E i) := by
  classical
  induction P using Finset.induction_on generalizing I with
  | empty =>
    refine ⟨I, Subset.rfl, ∅, Subset.rfl, by simp, fun _ _ _ _ h => h, ?_⟩
    intro a ha b hb
    obtain ⟨f, _, rfl⟩ := mem_sums.mp ha
    rwa [sum_empty, zero_add]
  | @insert v P hv ih =>
    obtain ⟨B, hb, hbc, Q, hq, hqmem, hqt⟩ := reserve_one hz R v
    obtain ⟨J, hj, W, hw, hc, hmem, hs⟩ := ih (I := I \ B)
      (fun i hi => hz i (mem_sdiff.mp hi).1)
    have he : ∀ u ∈ Q, u = v := fun _ hu => mem_singleton.mp (hq hu)
    have hd : Disjoint W Q := disjoint_left.mpr (by
      intro u hu hu'
      exact hv ((he u hu') ▸ hw hu))
    refine ⟨J, hj.trans sdiff_subset, W ∪ Q,
      union_subset (hw.trans (subset_insert _ _)) (fun u hu =>
        mem_insert.mpr (.inl (he u hu))), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hv, Nat.succ_mul]
      have := card_sdiff_add_card_eq_card hb
      omega
    · intro i hi u hu h
      rcases mem_insert.mp h with rfl | h
      · exact mem_union.mpr (.inr (hqmem _ (hj hi) hu))
      · exact mem_union.mpr (.inl (hmem i hi u hu h))
    · intro a ha b h
      obtain ⟨x, hx, y, hy, rfl⟩ := split_sum hd ha
      rw [← sum_sdiff hb (f := E), add_right_comm x y b]
      exact add_mem_add (hs x hx b h) (hqt hy)

/-- The number of omitted factors is at most m/t + t·R, where
m is the original number of distinct sums. -/
theorem select_factors (hz : ∀ i ∈ I, 0 ∈ E i) (R : ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ J ⊆ I, ∃ W : Finset ℕ, W.card ≤ t ∧ (∀ v ∈ W, 0 < v) ∧
      I.card - J.card ≤ (∑ i ∈ I, E i).card / t + t * R ∧
      (∀ i ∈ J, ∀ v ∈ E i, 0 < v → v ∈ W) ∧
      (∀ a ∈ sums W R, ∀ b ∈ ∑ i ∈ J, E i, a + b ∈ ∑ i ∈ I, E i) := by
  obtain ⟨K,hk,hk',hcost⟩ := prune hz t
  let P := (K.biUnion E).erase 0
  have hp : P.card ≤ t := (card_le_card (erase_subset _ _)).trans hk'
  obtain ⟨J,hj,W,hw,hc,hmem,hs⟩ := reserve (I := K) (E := E)
    (fun i hi => hz i (hk hi)) R P
  refine ⟨J, hj.trans hk, W, (card_le_card hw).trans hp,
    fun v hv => Nat.pos_of_ne_zero (mem_erase.mp (hw hv)).1, ?_, ?_, ?_⟩
  · have hdiv : I.card - K.card ≤ (∑ i ∈ I, E i).card / t := by
      apply (Nat.le_div_iff_mul_le ht).mpr
      rw [Nat.mul_comm]
      exact (Nat.le_add_right _ _).trans hcost
    have := hc.trans (Nat.mul_le_mul_right R hp)
    omega
  · intro i hi v hv h
    exact hmem i hi v hv (mem_erase.mpr ⟨h.ne', mem_biUnion.mpr ⟨i,hj hi,hv⟩⟩)
  · exact fun a ha b hb => support_mono hz hk (hs a ha b hb)

#print axioms reserve
#print axioms select_factors
end ShortFactor
