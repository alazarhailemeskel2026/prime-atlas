import StageChainChoice

/-!
# Counting a deterministic enlargement and the charges through it

The four-site estimate in the signing lemma is given one scale at a time.
The size bound proved here sums those counts up to the cutoff, then uses
the fourth power of the direct support bound. It allows arbitrary repeated
rows with different labels. The charge comparison is for one fixed stage
and never uses the number of sites in the whole experiment.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain

variable {V I : Type} [DecidableEq V] (S : I → Finset V) (L : Finset I)

/-- A uniform bound over scales extends to all local rows. -/
theorem four_scales (m : I → ℕ) (F : Finset ℕ) (d : ℕ) (hF : ∀ i ∈ L, m i ∈ F)
    (h : ∀ Q : Finset V, Q.card = 4 → ∀ s ∈ F,
      (L.filter fun i => m i = s ∧ Q ⊆ S i).card ≤ d) :
    Four S L (F.card * d) := by
  intro Q hQ
  let C := fun s => L.filter fun i => m i = s ∧ Q ⊆ S i
  have hsub : (L.filter fun i => Q ⊆ S i) ⊆ F.biUnion C := by
    intro i hi
    obtain ⟨hi,hq⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨m i,hF i hi,mem_filter.mpr ⟨hi,rfl,hq⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul F C d (h Q hQ))

theorem through (R : Finset V) (p : I → ℝ) (hp : ∀ i ∈ L, 0 ≤ p i)
    {c : ℝ} (h : ∀ v, ∑ i ∈ L with v ∈ S i, p i ≤ c) :
    (∑ i ∈ touch S L R, p i) ≤ R.card * c := by
  calc
    _ ≤ ∑ i ∈ L, ∑ v ∈ R, if v ∈ S i then p i else 0 := by
      unfold touch
      rw [sum_filter]
      refine sum_le_sum ?_
      intro i hi
      have ht : ∀ v ∈ R, 0 ≤ (if v ∈ S i then p i else 0) := by
        intro v _
        split
        · exact hp i hi
        · exact le_rfl
      split
      · rename_i he
        obtain ⟨v,hv⟩ := he
        have hm := mem_inter.mp hv
        have hstep := single_le_sum ht hm.2
        rwa [if_pos hm.1] at hstep
      · exact sum_nonneg ht
    _ = ∑ v ∈ R, ∑ i ∈ L with v ∈ S i, p i := by
      rw [sum_comm]
      simp_rw [sum_filter]
    _ ≤ ∑ _ ∈ R, c := sum_le_sum fun v _ => h v
    _ = R.card * c := by simp

def volume (K B d : ℕ) := K + K^4 * d * B

theorem enlarge_le {K B d : ℕ} (hd : Four S L d)
    (hB : ∀ i ∈ L, (S i).card ≤ B) {R : Finset V} (hk : R.card ≤ K) :
    (enlarge S L R).card ≤ volume K B d := by
  refine (size_enlarge S L hd hB R).trans ?_
  exact Nat.add_le_add hk (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left hk 4)))

/-- The two uniform incidence estimates control every possible next
choice at once, even when the next support depends on the output. -/
theorem both_charges (E : Finset I) (p e : I → ℝ) (hp : ∀ i ∈ L, 0 ≤ p i)
    (he : ∀ i ∈ E, 0 ≤ e i) {K B d : ℕ} {u w : ℝ}
    (hd : Four S L d) (hB : ∀ i ∈ L, (S i).card ≤ B)
    (hl : ∀ v, ∑ i ∈ L with v ∈ S i, p i ≤ u)
    (ha : ∀ v, ∑ i ∈ E with v ∈ S i, e i ≤ w)
    (hn : 0 ≤ u + w) (hcost : volume K B d * (u + w) ≤ 1)
    {R : Finset V} (hk : R.card ≤ K) :
    (∑ i ∈ steps S L R, p i) + (∑ i ∈ touch S E (enlarge S L R), e i) ≤ 1 := by
  let U := enlarge S L R
  have hs : steps S L R ⊆ touch S L U := filter_subset _ _
  have hm : ∑ i ∈ steps S L R, p i ≤ U.card * u :=
    (sum_le_sum_of_subset_of_nonneg hs
      (fun i hi _ => hp i ((touch_spec _ _).mp hi).1)).trans (through S L U p hp hl)
  refine (add_le_add hm (through S E U e he ha)).trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (enlarge_le S L hd hB hk)) hn).trans hcost

#print axioms four_scales
#print axioms both_charges
end StageChain
