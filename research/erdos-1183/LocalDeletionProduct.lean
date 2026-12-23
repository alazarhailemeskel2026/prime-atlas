import LocalDeletion

/-!
# Product laws and support intersection

Use independent finite alphabets with arbitrary, possibly unequal, real
probabilities. An exchange of coordinates in a pair of samples proves
independence from the joint avoidance of all nonneighbors. This gives
the local lemma and deletion bounds of Section 14 for finite experiments.
-/

set_option autoImplicit false
open Finset
open PredictableSigns (avoid mem_avoid Localized neighbors neighbors_subset)
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Law

variable {V ι : Type} [Fintype V] [DecidableEq V] {α : V → Type}
  [∀ v, Fintype (α v)]

/-- A product of independent laws, one for each site. -/
def tensor (p : ∀ v, Law (α v)) : Law (∀ v, α v) where
  weight x := ∏ v, (p v).weight (x v)
  nonneg x := prod_nonneg fun v _ => (p v).nonneg _
  total := by
    have he := Fintype.prod_sum (κ := α) (fun v a => (p v).weight a)
    simpa only [Law.total, prod_const_one] using he.symm

variable (p : ∀ v, Law (α v))

/-- Arbitrary one-coordinate observables factor under the product law. -/
theorem tensor_expect (f : ∀ v, α v → ℝ) :
    (∑ x, (tensor p).weight x * ∏ v, f v (x v)) =
      ∏ v, ∑ b, (p v).weight b * f v b := by
  rw [Fintype.prod_sum (κ := α)]
  simp only [tensor, prod_mul_distrib]

variable [∀ v, DecidableEq (α v)]

/-- Independence across a cut. Exchange the coordinates in K between
two outcomes, preserving the product of their weights. -/
theorem tensor_independent (K : Finset V) (A B : Finset (∀ v, α v))
    (hA : ∀ x y : (∀ v, α v), (∀ v, v ∉ K → x v = y v) → (x ∈ A ↔ y ∈ A))
    (hB : ∀ x y : (∀ v, α v), (∀ v ∈ K, x v = y v) → (x ∈ B ↔ y ∈ B)) :
    (tensor p).prob (A ∩ B) = (tensor p).prob A * (tensor p).prob B := by
  let r : ((∀ v, α v) × (∀ v, α v)) → ((∀ v, α v) × (∀ v, α v)) := fun z =>
    (fun v => if v ∈ K then z.2 v else z.1 v, fun v => if v ∈ K then z.1 v else z.2 v)
  have hr : Function.Involutive r := by
    intro z
    apply Prod.ext <;> funext v <;> by_cases h : v ∈ K <;> simp [r, h]
  let L := (A ∩ B) ×ˢ (univ : Finset (∀ v, α v))
  let M := A ×ˢ B
  have he : ∀ z, z ∈ L ↔ r z ∈ M := by
    intro z
    simp only [L, M, mem_product, mem_inter, mem_univ, and_true]
    apply and_congr
    · exact hA z.1 (r z).1 fun v hv => (if_neg hv).symm
    · exact hB z.1 (r z).2 fun v hv => (if_pos hv).symm
  let w := (tensor p).weight
  have hsum : (∑ z ∈ L, w z.1 * w z.2) = ∑ z ∈ M, w z.1 * w z.2 := by
    refine sum_nbij' r r (fun z hz => (he z).mp hz) ?_
      (fun z _ => hr z) (fun z _ => hr z) ?_
    · intro z hz
      exact (he (r z)).mpr (by rwa [hr z])
    · intro z _
      dsimp only [w, tensor]
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro v _
      by_cases h : v ∈ K <;> simp [r, h, mul_comm]
  have hm (X Y : Finset (∀ v, α v)) :
      (∑ z ∈ X ×ˢ Y, w z.1 * w z.2) = (tensor p).prob X * (tensor p).prob Y := by
    rw [sum_product, prob, prob, sum_mul]
    simp only [w, mul_sum]
  dsimp only [L, M] at hsum
  rwa [hm, hm, prob_univ, mul_one] at hsum

variable {bad : ι → Finset (∀ v, α v)} {S : ι → Finset V}
  {F : Finset ι} {c : ι → ℝ}

/-- The event indexed by i is independent of simultaneous avoidance
of the events in Q whenever their supports miss its support. -/
theorem tensor_avoid (hs : Localized bad F S) {i : ι} (hi : i ∈ F)
    {Q : Finset ι} (hQ : Q ⊆ F) (hd : ∀ j ∈ Q, Disjoint (S j) (S i)) :
    (tensor p).prob (avoid bad Q ∩ bad i) =
      (tensor p).prob (avoid bad Q) * (tensor p).prob (bad i) := by
  apply tensor_independent p (S i)
  · intro x y h
    simp only [mem_avoid]
    constructor
    · intro hx j hj hy
      exact hx j hj (hs j (hQ hj) y x (fun v hv =>
        (h v (Finset.disjoint_left.mp (hd j hj) hv)).symm) hy)
    · intro hy j hj hx
      exact hy j hj (hs j (hQ hj) x y (fun v hv =>
        h v (Finset.disjoint_left.mp (hd j hj) hv)) hx)
  · intro x y h
    exact ⟨hs i hi x y h, hs i hi y x (fun v hv => (h v hv).symm)⟩

variable [DecidableEq ι]

theorem tensor_charges (hs : Localized bad F S)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1)
    (hbase : ∀ i ∈ F, (tensor p).prob (bad i) ≤
      c i * ∏ j ∈ neighbors F S i, (1 - c j)) :
    (tensor p).Charges bad F c := by
  refine charges_of_nonneighbors (neighbors F S) (fun _ _ => neighbors_subset) hc ?_
  intro i hi Q hQ hn hd
  have hdis : ∀ j ∈ Q, Disjoint (S j) (S i) := by
    intro j hj
    have hne : j ≠ i := fun e => hn (e ▸ hj)
    by_contra h
    exact Finset.disjoint_left.mp hd
      (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hQ hj⟩, h⟩) hj
  rw [tensor_avoid p hs hi hQ hdis, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbase i hi) ((tensor p).prob_nonneg _)

/-- Section 14, local lemma and deletion. The four fields of Bounds
give positive avoidance probabilities, the conditional probability
bound, the expectation inequality, and the exponential price bound. -/
theorem local_lemma (hs : Localized bad F S)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i < 1)
    (hbase : ∀ i ∈ F, (tensor p).prob (bad i) ≤
      c i * ∏ j ∈ neighbors F S i, (1 - c j)) :
    (tensor p).Bounds bad F c :=
  (tensor_charges p hs (fun i hi => ⟨(hc i hi).1, (hc i hi).2.le⟩) hbase).bounds hc

#print axioms tensor_expect
#print axioms tensor_independent
#print axioms tensor_avoid
#print axioms local_lemma

end Law
end LocalDeletion
