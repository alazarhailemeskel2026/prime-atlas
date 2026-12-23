import PilotRegularCells

/-!
# Clusters of nearby lower centers

A cluster's centers have spread at most 10(b+1)r. The cells meeting
the latest left endpoint are charged to that level. Every other cell
uses only atoms moving in the common spread or available at that last
endpoint. A greedy partition turns this bound into a factor times the
number of separated representatives.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open WeightedPoset WeightedLevel LevelProduct

namespace Cells

variable {P : Type} [Fintype P] [PartialOrder P]
  {a : P → ℕ} {S : Finset ℕ} {f : ℕ → Cell P} {b r : ℕ}

/-- All moving atoms in earlier cells lie in this common set. -/
def reservoir (a : P → ℕ) (r : ℕ) (p k : Cell P) : Finset P :=
  (A P k.lo \ A P p.lo) ∪ k.Q ∪ small a k r

private theorem reservoir_sub {p c k : Cell P} (hl : p.lo ≤ c.lo)
    (hu : c.hi < k.lo) (hr : len a c ≤ r) : c.Q ⊆ reservoir a r p k := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := Cell.mem_whole.mp (Cell.mem_Q.mp hx).1
  by_cases hm : x ∈ A P k.lo
  · have hn : x ∉ A P p.lo := fun h => not_lt_of_ge (hl.trans h₂) (A_switch.mp h)
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hm,hn⟩))))
  have hxk : x ∈ k.whole := Cell.mem_whole.mpr
    ⟨h₁.trans (hu.le.trans k.ordered), le_of_not_gt (fun h => hm (A_switch.mpr h))⟩
  by_cases hp : x ∈ k.H
  · have hw := one_mass a hx
    unfold len at hr
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,by omega⟩))
  exact mem_union.mpr (.inl (mem_union.mpr (.inr (Cell.mem_Q.mpr ⟨hxk,hp⟩))))

private theorem reservoir_mass (h : Data a S f b) {p k : ℕ}
    (hk : k ∈ S) (hpk : (f p).lo ≤ (f k).lo) (hr : len a (f k) ≤ r)
    (hs : center a (f k) ≤ center a (f p) + 10*(b+1)*r) :
    mass a (reservoir a r (f p) (f k)) ≤ 12*(b+1)*r := by
  let E := A P (f k).lo \ A P (f p).lo
  have he : mass a E + center a (f p) = center a (f k) :=
    sum_sdiff (A_mono hpk (f k).lo_at.bound)
  have h₁ := (h.light hk hr).2
  have h₂ := union_le a E (f k).Q
  have h₃ := union_le a (E ∪ (f k).Q) (small a (f k) r)
  have h₄ : r ≤ (b+1)*r := by rw [Nat.succ_mul]; omega
  change mass a (E ∪ (f k).Q ∪ small a (f k) r) ≤ _
  rw [Nat.mul_assoc] at hs ⊢
  unfold len at hr
  omega

/-- A uniform upper bound on the sum of lengths over one cluster. -/
theorem Data.cluster (h : Data a S f b) (hr : ∀ i ∈ S, len a (f i) ≤ r)
    (hs : ∀ i ∈ S, ∀ j ∈ S, center a (f i) ≤ center a (f j) + 10*(b+1)*r) :
    (∑ i ∈ S, len a (f i)) ≤ 49*(b+1)^2*r := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]; exact Nat.zero_le _
  obtain ⟨p, hp, hlo⟩ := S.exists_min_image (fun i => (f i).lo) hne
  obtain ⟨k, hk, hhi⟩ := S.exists_max_image (fun i => (f i).lo) hne
  let Z := fun i => (f i).At (f k).lo
  let W := S.filter Z
  let V := S.filter fun i => ¬ Z i
  have hw : (∑ i ∈ W, len a (f i)) ≤ (b+1)*r := by
    have hh : (∑ i ∈ W, len a (f i)) ≤ ∑ _ ∈ W, r :=
      sum_le_sum fun i hi => hr i (mem_filter.mp hi).1
    rw [sum_const, smul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (h.overlap _))
  have hp' : ∀ i ∈ V, (f i).Q ⊆ reservoir a r (f p) (f k) := by
    intro i hi
    obtain ⟨hi, hni⟩ := mem_filter.mp hi
    have hlast : (f i).hi < (f k).lo := lt_of_not_ge fun hn => hni ⟨hhi i hi, hn⟩
    exact reservoir_sub (hlo i hi) hlast (hr i hi)
  have hv := (h.restrict (show V ⊆ S from filter_subset _ _)).lengths hp'
  have hu := hv.trans (Nat.mul_le_mul_left _
    (reservoir_mass h hk (hlo k hk) (hr k hk) (hs k hk p hp)))
  rw [← sum_filter_add_sum_filter_not S Z]
  apply le_trans (Nat.add_le_add hw hu)
  calc
    _ = (b+1)*r + 48*(b+1)^2*r := by ring
    _ ≤ (b+1)^2*r + 48*(b+1)^2*r := by
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_right
      rw [sq, Nat.mul_succ]
      omega
    _ = _ := by ring

/-- Select one leftmost representative per group of close centers. -/
theorem greedy (S : Finset ℕ) (v w : ℕ → ℕ) {δ C : ℕ} (hd : 0 < δ)
    (hg : ∀ D ⊆ S, (∀ i ∈ D, ∀ j ∈ D, v i ≤ v j + δ) → ∑ i ∈ D, w i ≤ C) :
    ∃ W ⊆ S, (∀ i ∈ W, ∀ j ∈ W, i ≠ j → v i ≤ v j → v i + δ ≤ v j) ∧
      ∑ i ∈ S, w i ≤ W.card * C := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    obtain ⟨p, hp, hlo⟩ := S.exists_min_image v hne
    let Z := fun i => v i < v p + δ
    let D := S.filter Z
    let R := S.filter fun i => ¬ Z i
    have hr : R ⊂ S := by
      refine ⟨filter_subset _ _, fun h => (mem_filter.mp (h hp)).2 ?_⟩
      unfold Z
      omega
    have hs : ∑ i ∈ D, w i ≤ C := by
      apply hg D (filter_subset _ _)
      intro i hi j hj
      have x : v i < v p + δ := (mem_filter.mp hi).2
      have y := hlo j (mem_filter.mp hj).1
      omega
    obtain ⟨W, hw, hs', hsum⟩ := ih R hr (fun U hu => hg U (hu.trans hr.1))
    have he (j : ℕ) (hj : j ∈ W) : v p + δ ≤ v j :=
      le_of_not_gt (mem_filter.mp (hw hj)).2
    have hn : p ∉ W := by intro h; have := he p h; omega
    refine ⟨insert p W, insert_subset hp (hw.trans hr.1), ?_, ?_⟩
    · intro i hi j hj hne' hle
      rcases mem_insert.mp hi with ei | hi' <;> rcases mem_insert.mp hj with ej | hj'
      · exact (hne' (ei.trans ej.symm)).elim
      · rw [ei]
        exact he j hj'
      · rw [ej] at hle
        have := he i hi'
        omega
      · exact hs' i hi' j hj' hne' hle
    · rw [← sum_filter_add_sum_filter_not S Z, card_insert_of_notMem hn, Nat.succ_mul]
      apply le_trans (Nat.add_le_add hs hsum)
      exact le_of_eq (Nat.add_comm _ _)

#print axioms Data.cluster
#print axioms greedy
end Cells
end PilotRegular
