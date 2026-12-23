import WeightedDeletionExchange
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A closed restriction excluding any specified ideal

The rule requires a chosen membership to imply another membership.
A missing antecedent is interpreted as always true, a missing consequent
as always false. This also handles the endpoints or a very short lattice.

For an integer bound b on the width, an excluded ideal of size t costs
at most (2b-1)b ideals. Every loss has ordinary size within b-1 of t.
All restrictions are applied to the original lattice and may be
intersected for any finite set of target ideals.
-/

set_option autoImplicit false
noncomputable section

namespace WeightedDeletion
open Finset WeightedPoset WeightedLevel
open Erdos1183 (Closed)

variable {P : Type}

section Witnesses

def test (d : Prop) : Option P → Finset P → Prop
  | none, _ => d
  | some p, J => p ∈ J

theorem test_union [DecidableEq P] (d : Prop) (x : Option P) (I J : Finset P) :
    test d x (I ∪ J) ↔ test d x I ∨ test d x J := by
  cases x <;> simp [test]

theorem test_inter [DecidableEq P] (d : Prop) (x : Option P) (I J : Finset P) :
    test d x (I ∩ J) ↔ test d x I ∧ test d x J := by
  cases x <;> simp [test]

variable [PartialOrder P] [Fintype P] {b : ℕ}

/-- A witness present in the target and absent throughout distant lower levels. -/
theorem low_witness (hb : width (ideals P) ≤ b) (I : Finset P) :
    ∃ x : Option P, test True x I ∧
      ∀ J ∈ ideals P, test True x J → I.card < J.card + b := by
  classical
  by_cases ht : b ≤ I.card
  · let k := I.card - b
    have hk : k ≤ Fintype.card P := (Nat.sub_le _ _).trans I.card_le_univ
    have hu := (level_bounds hk).1
    have hw := (level_le_width P k).trans hb
    have hlt : (B P k).card < I.card := by unfold k at *; omega
    obtain ⟨x, hx⟩ := sdiff_nonempty_of_card_lt_card hlt
    obtain ⟨hxi, hxb⟩ := mem_sdiff.mp hx
    refine ⟨some x, hxi, ?_⟩
    intro J hj hxj
    by_contra h
    have hjk : J.card ≤ k := by unfold k; omega
    exact hxb (B_mono hjk hk (subset_B (mem_level.mpr ⟨hj, rfl⟩) hxj))
  · exact ⟨none, trivial, fun _ _ _ => by omega⟩

/-- A witness missing in the target and present throughout distant upper levels. -/
theorem high_witness (hb : width (ideals P) ≤ b) (I : Finset P) :
    ∃ y : Option P, ¬ test False y I ∧
      ∀ J ∈ ideals P, ¬ test False y J → J.card < I.card + b := by
  classical
  by_cases ht : I.card + b ≤ Fintype.card P
  · have hl := (level_bounds ht).2
    have hw := (level_le_width P (I.card + b)).trans hb
    have hlt : I.card < (A P (I.card + b)).card := by omega
    obtain ⟨y, hy⟩ := sdiff_nonempty_of_card_lt_card hlt
    obtain ⟨hya, hyi⟩ := mem_sdiff.mp hy
    refine ⟨some y, hyi, ?_⟩
    intro J hj hyj
    by_contra h
    have hjk : I.card + b ≤ J.card := by omega
    exact hyj (A_subset (mem_level.mpr ⟨hj, rfl⟩) (A_mono hjk J.card_le_univ hya))
  · refine ⟨none, not_false, ?_⟩
    intro J _ _
    have := J.card_le_univ
    omega

/-- The implication, including the two kinds of missing witness. -/
def restrict (x y : Option P) : Finset (Finset P) := by
  classical
  exact (ideals P).filter (fun J => test True x J → test False y J)

theorem mem_restrict {x y : Option P} {J : Finset P} :
    J ∈ restrict x y ↔ J ∈ ideals P ∧ (test True x J → test False y J) := by
  classical
  exact mem_filter

theorem restrict_closed [DecidableEq P] (x y : Option P) : Closed (restrict x y) := by
  intro I hi J hj
  obtain ⟨hid, hi'⟩ := mem_restrict.mp hi
  obtain ⟨hjd, hj'⟩ := mem_restrict.mp hj
  obtain ⟨hu, hn⟩ := ideals_closed I hid J hjd
  constructor
  · refine mem_restrict.mpr ⟨hu, ?_⟩
    rw [test_union, test_union]
    exact fun h => h.imp hi' hj'
  · refine mem_restrict.mpr ⟨hn, ?_⟩
    rw [test_inter, test_inter]
    exact fun h => ⟨hi' h.1, hj' h.2⟩

end Witnesses

variable {R : Type}

/-- A common size bound for members of an indexed union. -/
theorem union_bound [DecidableEq P] (S : Finset R) (F : R → Finset P)
    (c : ℕ) (hc : ∀ j ∈ S, (F j).card ≤ c) :
    (S.biUnion F).card ≤ S.card * c := by
  calc
    (S.biUnion F).card ≤ ∑ j ∈ S, (F j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ S, c := sum_le_sum hc
    _ = S.card * c := by simp [sum_const, Nat.nsmul_eq_mul]

variable [PartialOrder P] [Fintype P] {b : ℕ}

/-- Count a band of levels. Truncation at zero can only shorten it. -/
theorem band_card (hb : width (ideals P) ≤ b) (t : ℕ)
    (D : Finset (Finset P)) (hd : D ⊆ ideals P)
    (hband : ∀ J ∈ D, t < J.card + b ∧ J.card < t + b) :
    D.card ≤ (2 * b - 1) * b := by
  classical
  let lo := t + 1 - b
  let T := (range (2 * b - 1)).image (fun i => lo + i)
  have ht : T.card ≤ 2 * b - 1 := card_image_le.trans (card_range _).le
  have hsub : D ⊆ T.biUnion (level P) := by
    intro J hj
    obtain ⟨hl, hu⟩ := hband J hj
    have hm : J.card ∈ T := by
      refine mem_image.mpr ⟨J.card - lo, mem_range.mpr ?_, ?_⟩
      · unfold lo; omega
      · unfold lo; omega
    exact mem_biUnion.mpr ⟨J.card, hm, mem_level.mpr ⟨hd hj, rfl⟩⟩
  exact (card_le_card hsub).trans ((union_bound T (level P) b
    (fun k _ => (level_le_width P k).trans hb)).trans (Nat.mul_le_mul_right b ht))

variable [DecidableEq P]

theorem omit_one (hb : width (ideals P) ≤ b) (I : Finset P) :
    ∃ F ⊆ ideals P, Closed F ∧ I ∉ F ∧
      (ideals P \ F).card ≤ (2 * b - 1) * b := by
  obtain ⟨x, hxi, hl⟩ := low_witness hb I
  obtain ⟨y, hyi, hu⟩ := high_witness hb I
  refine ⟨restrict x y, fun _ h => (mem_restrict.mp h).1, restrict_closed _ _,
    fun hi => hyi ((mem_restrict.mp hi).2 hxi), ?_⟩
  apply band_card hb I.card _ sdiff_subset
  intro J hj
  obtain ⟨hjd, hn⟩ := mem_sdiff.mp hj
  have hn' : ¬ (test True x J → test False y J) :=
    fun h => hn (mem_restrict.mpr ⟨hjd, h⟩)
  obtain ⟨hx, hy⟩ := _root_.not_imp.mp hn'
  exact ⟨hl _ hjd hx, hu _ hjd hy⟩

omit [PartialOrder P] [Fintype P] in
theorem closed_inter {F G : Finset (Finset P)} (hf : Closed F) (hg : Closed G) :
    Closed (F ∩ G) := by
  intro I hi J hj
  obtain ⟨hif, hig⟩ := mem_inter.mp hi
  obtain ⟨hjf, hjg⟩ := mem_inter.mp hj
  obtain ⟨hf₁, hf₂⟩ := hf _ hif _ hjf
  obtain ⟨hg₁, hg₂⟩ := hg _ hig _ hjg
  exact ⟨mem_inter.mpr ⟨hf₁, hg₁⟩, mem_inter.mpr ⟨hf₂, hg₂⟩⟩

/-- Intersect the restrictions for the targets, counting each loss only
    against the original lattice. -/
theorem omit_many (hb : width (ideals P) ≤ b) (C : Finset (Finset P)) :
    ∃ F ⊆ ideals P, Closed F ∧ Disjoint C F ∧
      (ideals P \ F).card ≤ C.card * ((2 * b - 1) * b) := by
  induction C using Finset.induction_on with
  | empty => exact ⟨_, Subset.rfl, ideals_closed, by simp, by simp⟩
  | @insert I C hn ih =>
    obtain ⟨F, hf, hcf, hdf, hlf⟩ := omit_one hb I
    obtain ⟨G, _, hcg, hdg, hlg⟩ := ih
    refine ⟨F ∩ G, inter_subset_left.trans hf, closed_inter hcf hcg, ?_, ?_⟩
    · apply disjoint_left.mpr
      intro J hj hfg
      obtain ⟨hjf, hjg⟩ := mem_inter.mp hfg
      rcases mem_insert.mp hj with h | h
      · exact hdf (h ▸ hjf)
      · exact disjoint_left.mp hdg h hjg
    · have hs : ideals P \ (F ∩ G) ⊆ (ideals P \ F) ∪ (ideals P \ G) := by
        intro J hj
        obtain ⟨hjd, hn'⟩ := mem_sdiff.mp hj
        by_cases hjf : J ∈ F
        · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hjd,
            fun hjg => hn' (mem_inter.mpr ⟨hjf, hjg⟩)⟩))
        · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hjd, hjf⟩))
      rw [card_insert_of_notMem hn, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hlf hlg))

#print axioms low_witness
#print axioms high_witness
#print axioms omit_one
#print axioms omit_many

end WeightedDeletion
