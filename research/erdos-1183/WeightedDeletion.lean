import WeightedDeletionBlocks
import WeightedDeletionRestrict

/-!
# Single-rank deletion with a cubic loss

For a finite poset with positive integral weights and an integer shift,
we allow the empty family and preserve both union and intersection.
Removing a specified weighted rank costs at most (2b-1)b² ideals for
integer width b, hence at most 2B³ for a real upper bound B.

The restrictions can be imposed simultaneously for a finite set of
forbidden ranks. Every nonempty result has the weighted representation
of Reweighted, with unchanged ranks, exact width, and nonincreasing cost
for every nonnegative subadditive function on positive integers.
-/

set_option autoImplicit false
noncomputable section

namespace WeightedDeletion
open Finset WeightedPoset
open Erdos1183 (Closed)

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

/-- The family produced by a deletion, including the possible empty case. -/
structure Survivors (a : P → ℕ) (s : ℤ) (Z : Finset ℤ) (F : Finset (Finset P)) : Prop where
  subset : F ⊆ ideals P
  closed : Closed F
  avoids : ∀ I ∈ F, rank s a I ∉ Z
  width_le : width F ≤ width (ideals P)
  representation : F.Nonempty → Reweighted F a s

/-- Delete a finite set of ranks by intersecting restrictions on the
    original lattice. The estimate retains the smaller integer constant. -/
theorem delete_ranks_nat (a : P → ℕ) (ha : ∀ p, 0 < a p) (s : ℤ)
    (Z : Finset ℤ) {b : ℕ} (hb : width (ideals P) ≤ b) :
    ∃ F, Survivors a s Z F ∧
      (ideals P \ F).card ≤ Z.card * (b * ((2 * b - 1) * b)) := by
  let E := fun z : ℤ => (ideals P).filter (fun I => rank s a I = z)
  let C := Z.biUnion E
  have hc : C.card ≤ Z.card * b :=
    union_bound Z E b (fun z _ => (rank_multiplicity (ideals P) a ha s z).trans hb)
  obtain ⟨F, hf, hcl, hd, hcost⟩ := omit_many hb C
  refine ⟨F, ⟨hf, hcl, ?_, width_mono hf, reweight a ha s hcl⟩, ?_⟩
  · intro I hi hz
    have hI : I ∈ C := mem_biUnion.mpr
      ⟨_, hz, mem_filter.mpr ⟨hf hi, rfl⟩⟩
    exact disjoint_left.mp hd hI hi
  · rw [← Nat.mul_assoc Z.card b]
    exact hcost.trans (Nat.mul_le_mul_right _ hc)

private theorem cubic (b : ℕ) : b * ((2 * b - 1) * b) ≤ 2 * b ^ 3 := by
  calc
    b * ((2 * b - 1) * b) ≤ b * (2 * b * b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ = 2 * b ^ 3 := by simp only [pow_succ, pow_zero, Nat.one_mul]; ac_rfl

/-- The finite-rank version for a real width bound. -/
theorem delete_ranks (a : P → ℕ) (ha : ∀ p, 0 < a p) (s : ℤ)
    (Z : Finset ℤ) {R : ℝ} (hw : (width (ideals P) : ℝ) ≤ R) :
    ∃ F, Survivors a s Z F ∧
      ((ideals P \ F).card : ℝ) ≤ (Z.card : ℝ) * (2 * R ^ 3) := by
  let b := width (ideals P)
  obtain ⟨F, hf, hl⟩ := delete_ranks_nat a ha s Z (le_refl b)
  have hnat := hl.trans (Nat.mul_le_mul_left _ (cubic b))
  have hreal : ((ideals P \ F).card : ℝ) ≤ ((Z.card * (2 * b ^ 3) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hreal
  refine ⟨F, hf, hreal.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg b) hw 3) zero_le_two)
    (Nat.cast_nonneg _)

/-- Single-rank deletion. The bound on R already implies R ≥ 1 since
    the original lattice contains the empty ideal. -/
theorem delete_rank (a : P → ℕ) (ha : ∀ p, 0 < a p) (s z : ℤ)
    {R : ℝ} (hw : (width (ideals P) : ℝ) ≤ R) :
    ∃ F ⊆ ideals P, Closed F ∧ (∀ I ∈ F, rank s a I ≠ z) ∧
      width F ≤ width (ideals P) ∧ ((ideals P \ F).card : ℝ) ≤ 2 * R ^ 3 ∧
      (F.Nonempty → Reweighted F a s) := by
  obtain ⟨F, hf, hl⟩ := delete_ranks a ha s {z} hw
  refine ⟨F, hf.subset, hf.closed, ?_, hf.width_le, ?_, hf.representation⟩
  · exact fun I hi h => hf.avoids I hi (mem_singleton.mpr h)
  · simpa only [card_singleton, Nat.cast_one, one_mul] using hl

#print axioms delete_ranks_nat
#print axioms delete_ranks
#print axioms delete_rank

end WeightedDeletion
