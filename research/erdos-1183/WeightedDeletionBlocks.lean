import WeightedDeletionBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
# Weighted representation after restriction

Every nonempty closed subfamily of a power set can be represented using
the membership patterns of its coordinates. When these coordinates already
have positive integer weights, merging equal patterns sums their weights,
and the coordinates present in every set contribute to the new shift.

The same representation works simultaneously for all nonnegative,
subadditive real costs defined on the positive integers. No condition on
the cost at zero is used.
-/

set_option autoImplicit false
noncomputable section

namespace WeightedDeletion
open Finset WeightedPoset
open Erdos1183 (Closed)

variable {P Q : Type}

/-- Weights on the new atoms and shift after removing constant coordinates. -/
def merged (D : Blocks Q P) (a : P → ℕ) (q : Q) := mass a (D.part q)

def shifted (D : Blocks Q P) (a : P → ℕ) (s : ℤ) := rank s a D.base

theorem merged_pos (D : Blocks Q P) (a : P → ℕ) (ha : ∀ p, 0 < a p) (q : Q) :
    0 < merged D a q :=
  lt_of_lt_of_le (card_pos.mpr (D.occupied q)) (card_le_mass a ha (D.part q))

theorem merged_mass [DecidableEq P] (D : Blocks Q P) (a : P → ℕ) (I : Finset Q) :
    mass a (D.put I) = mass a D.base + mass (merged D a) I := by
  have hb : Disjoint D.base (I.biUnion D.part) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨q, _, hq⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (D.outside q) hx hq
  have hd : (I : Set Q).PairwiseDisjoint D.part := fun _ _ _ _ hn => D.apart hn
  unfold mass
  rw [Blocks.put, sum_union hb, sum_biUnion hd]
  rfl

theorem merged_rank [DecidableEq P] (D : Blocks Q P) (a : P → ℕ)
    (s : ℤ) (I : Finset Q) :
    rank (shifted D a s) (merged D a) I = rank s a (D.put I) := by
  simp only [shifted, rank, merged_mass, Int.natCast_add, add_assoc]

/-- The hypotheses concern positive inputs only. -/
structure Admissible (c : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 < n → 0 ≤ c n
  subadd : ∀ m n, 0 < m → 0 < n → c (m + n) ≤ c m + c n

theorem Admissible.group {c : ℕ → ℝ} (hc : Admissible c) (a : P → ℕ)
    (ha : ∀ p, 0 < a p) {S : Finset P} (hs : S.Nonempty) :
    c (mass a S) ≤ ∑ p ∈ S, c (a p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert p S hn ih =>
    by_cases h : S.Nonempty
    · have hm := lt_of_lt_of_le (card_pos.mpr h) (card_le_mass a ha S)
      have he : mass a (insert p S) = a p + mass a S := sum_insert hn
      rw [he, sum_insert hn]
      exact (hc.subadd _ _ (ha p) hm).trans (add_le_add_left (ih h) _)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [mass]

theorem merged_cost [Fintype P] [Fintype Q] (D : Blocks Q P) (a : P → ℕ)
    (ha : ∀ p, 0 < a p) (c : ℕ → ℝ) (hc : Admissible c) :
    ∑ q, c (merged D a q) ≤ ∑ p, c (a p) := by
  classical
  have hd : (univ : Finset Q).toSet.PairwiseDisjoint D.part :=
    fun _ _ _ _ hn => D.apart hn
  calc
    ∑ q, c (merged D a q) ≤ ∑ q, ∑ p ∈ D.part q, c (a p) :=
      sum_le_sum fun q _ => hc.group a ha (D.occupied q)
    _ = ∑ p ∈ univ.biUnion D.part, c (a p) := (sum_biUnion hd).symm
    _ ≤ ∑ p, c (a p) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hc.nonneg _ (ha p))

variable [Fintype P] [DecidableEq P]

/-- A simultaneous certificate for the new atom poset after a nonempty
    restriction. Its coordinate map is an order isomorphism by Blocks.iso. -/
structure Reweighted (F : Finset (Finset P)) (a : P → ℕ) (s : ℤ) : Prop where
  family : F = (coordinates F).family
  positive : ∀ q, 0 < merged (coordinates F) a q
  sizes : (ideals (Atom F)).card = F.card
  widths : width (ideals (Atom F)) = width F
  ranks : ∀ I, rank (shifted (coordinates F) a s) (merged (coordinates F) a) I =
    rank s a ((coordinates F).put I)
  costs : ∀ c : ℕ → ℝ, Admissible c →
    ∑ q, c (merged (coordinates F) a q) ≤ ∑ p, c (a p)

/-- The old coordinates themselves serve as the ground set for the new
    block representation. This accounts for both constant and merged atoms. -/
theorem reweight (a : P → ℕ) (ha : ∀ p, 0 < a p) (s : ℤ)
    {F : Finset (Finset P)} (hc : Closed F) (hne : F.Nonempty) :
    Reweighted F a s := by
  have he := represent hc hne
  refine ⟨he, merged_pos _ a ha, (representation_counts hc hne).1.symm,
    ?_, merged_rank _ a s, merged_cost _ a ha⟩
  exact (width_family (coordinates F)).symm.trans (congrArg width he.symm)

#print axioms merged_rank
#print axioms merged_cost
#print axioms reweight

end WeightedDeletion
