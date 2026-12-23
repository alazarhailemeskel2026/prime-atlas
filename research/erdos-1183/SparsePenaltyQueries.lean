import SparsePenaltyShifts
import SparsePenaltyRates
import Mathlib.Tactic.GCongr

/-!
# The simultaneous smaller tests

At a parent scale X = n^(1/1000) it suffices to test shift masks of
size at most ⌊X⌋. This is a looser cutoff than a logarithm and still
fits the concentration budget. Each pair of carrier endpoints and
each mask from S+(A-A) gives one query. The same ambient set of
independent signs supports every query and the original trial.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset LevelProduct
open scoped Classical

def masks (U : Finset ℤ) (k : ℕ) := U.powerset.filter fun T => T.card ≤ k

variable {U T A S : Finset ℤ} {k : ℕ} {X : ℝ}

theorem mem_masks : T ∈ masks U k ↔ T ⊆ U ∧ T.card ≤ k := by
  rw [masks, mem_filter, mem_powerset]

theorem masks_bound (U : Finset ℤ) (k : ℕ) :
    (masks U k).card ≤ (1 + U.card)^k := by
  induction k with
  | zero =>
    have h : masks U 0 ⊆ {∅} := by
      intro T ht
      exact mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_masks.mp ht).2))
    exact (card_le_card h).trans (by simp)
  | succ k ih =>
    let D := U.biUnion fun x => (masks U k).image (insert x)
    have h : masks U (k+1) ⊆ masks U k ∪ D := by
      intro T ht
      obtain ⟨h₁, h₂⟩ := mem_masks.mp ht
      by_cases hc : T.card ≤ k
      · exact mem_union_left _ (mem_masks.mpr ⟨h₁, hc⟩)
      · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
        have he := card_erase_of_mem hx
        exact mem_union_right _ (mem_biUnion.mpr ⟨x, h₁ hx, mem_image.mpr
          ⟨T.erase x, mem_masks.mpr ⟨(erase_subset _ _).trans h₁, by omega⟩, insert_erase hx⟩⟩)
    have hd : D.card ≤ U.card * (1 + U.card)^k :=
      card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans ih)
    rw [pow_succ', add_mul, one_mul]
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add ih hd))

abbrev Query := (ℤ × ℤ) × Finset ℤ

def queries (A S : Finset ℤ) (X : ℝ) : Finset Query :=
  (A ×ˢ A) ×ˢ masks (sums S (differences A)) ⌊X⌋₊

def ambient (A S : Finset ℤ) := sums A (sums S (differences A))

namespace Query

def sites (q : Query) (A : Finset ℤ) := window A q.1.1 q.1.2

theorem sites_subset (q : Query) (A : Finset ℤ) : q.sites A ⊆ A :=
  filter_subset _ _

end Query

theorem mem_queries {q : Query} :
    q ∈ queries A S X ↔ (q.1.1 ∈ A ∧ q.1.2 ∈ A) ∧
      q.2 ⊆ sums S (differences A) ∧ q.2.card ≤ ⌊X⌋₊ := by
  rw [queries, mem_product, mem_product, mem_masks]

theorem queries_bound (A S : Finset ℤ) (X : ℝ) :
    (queries A S X).card ≤ A.card^2 * (1 + S.card * A.card^2)^⌊X⌋₊ := by
  rw [queries, card_product, card_product, ← sq]
  exact Nat.mul_le_mul_left _ ((masks_bound _ _).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_left (shifted_card S A) _) _))

theorem parent_subset (A S : Finset ℤ) : sums A S ⊆ ambient A S := by
  intro w hw
  obtain ⟨x, hx, t, ht, rfl⟩ := mem_sums.mp hw
  have h₀ : 0 ∈ differences A :=
    mem_image.mpr ⟨(x, x), mem_product.mpr ⟨hx, hx⟩, sub_self _⟩
  exact mem_sums.mpr ⟨x, hx, t, mem_sums.mpr ⟨t, ht, 0, h₀, add_zero _⟩, rfl⟩

theorem carrier_subset (A : Finset ℤ) (hs : (0 : ℤ) ∈ S) : A ⊆ ambient A S :=
  fun x hx => parent_subset A S (mem_sums.mpr ⟨x, hx, 0, hs, add_zero _⟩)

theorem query_subset {q : Query} (hq : q ∈ queries A S X) :
    sums (q.sites A) q.2 ⊆ ambient A S := by
  intro w hw
  obtain ⟨x, hx, t, ht, rfl⟩ := mem_sums.mp hw
  exact mem_sums.mpr ⟨x, q.sites_subset A hx, t, (mem_queries.mp hq).2.1 ht, rfl⟩

/-- A cardinality estimate using only the real parent scale. -/
theorem queries_real (hX : X = scale A.card) (hx : 16 ≤ X) (hs : S.card ≤ ⌊X⌋₊) :
    ((queries A S X).card : ℝ) ≤ X^2000 * (X^2002)^⌊X⌋₊ := by
  have hx' : 1 ≤ X := (show (1 : ℝ) ≤ 16 by norm_num).trans hx
  have hx₀ := zero_lt_one.trans_le hx'
  have hn : (A.card : ℝ)^2 = X^2000 := by
    rw [hX, ← scale_pow A.card, ← pow_mul]
  have hs' := (Nat.cast_le.mpr hs).trans (Nat.floor_le hx₀.le)
  have h₁ : 1 + (S.card : ℝ) * X^2000 ≤ X^2002 := by
    calc
      _ ≤ X^2001 + X * X^2000 := add_le_add (one_le_pow₀ hx')
        (mul_le_mul_of_nonneg_right hs' (pow_nonneg hx₀.le _))
      _ = 2 * X^2001 := by ring
      _ ≤ X * X^2001 := mul_le_mul_of_nonneg_right
        ((show (2 : ℝ) ≤ 16 by norm_num).trans hx) (pow_nonneg hx₀.le _)
      _ = _ := by ring
  refine (Nat.cast_le.mpr (queries_bound A S X)).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_pow, hn]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) (pow_nonneg hx₀.le _)

#print axioms masks_bound
#print axioms queries_bound
#print axioms query_subset
#print axioms queries_real
end SparsePenalty
