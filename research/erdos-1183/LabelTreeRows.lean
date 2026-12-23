import LabelTreeBlocks
import StageChainChoice

/-!
# Introduction blocks and witness lengths for all stage rows

For every row take its own block at the real subscript 2m^1.001 rounded
up to an allowed dyadic value. The local depth bound gives a count which
does not depend on the largest scale in the entire stage. Individual
rows have at most 8m³ witness entries and list rows with at most Cm³
sites have at most 8Cm⁵ entries. All support bounds count distinct
sites. Repeated rows keep their original indices.
-/

set_option autoImplicit false
open Finset StageBudgets PredictableSigns StageRaw
open scoped Classical
noncomputable section

namespace LabelTree.Realization

variable {V I α : Type} [Fintype V] [LinearOrder V] {P : ℕ → V → α}
  (R : Realization P) (S : Stage V I ℝ) (m : I → ℕ)

def D (i : I) : Plan V := R.cut (introCut (m i)) (rowSupport (S.row i))

theorem inside (i : I) : (R.D S m i).Inside R.t := R.cut_inside _ _

theorem depth (i : I) : (R.D S m i).depth ≤ index (introCut (m i)) + 1 :=
  R.cut_depth _ _

theorem intro (h : ∀ i ∈ S.priority, ∀ u ∈ rowSupport (S.row i),
    ∀ v ∈ rowSupport (S.row i), R.p (introCut (m i)) u = R.p (introCut (m i)) v) :
    StageChain.Intro S R.t (R.D S m) :=
  ⟨R.sorted,fun i _ => R.inside S m i,fun i hi => R.cut_cover _ _ (h i hi)⟩

/-- The basic form uses the actual support cardinality of each row. -/
theorem table_length (i : I) (hm : 1 ≤ m i) :
    (((S.row i).table (R.D S m i) []).length : ℝ) ≤
      (rowSupport (S.row i)).card * (8 * (m i : ℝ)^2) := by
  let b := R.D S m i
  let r := S.row i
  have hn := StageChain.inside_nodup (R.inside S m i) R.sorted.nodup
  have hs : (b.sites.filter r.support).toFinset ⊆ rowSupport r := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ v, (List.mem_filter.mp (List.mem_toFinset.mp hv)).2⟩
  have hl := card_le_card hs
  rw [List.toFinset_card_of_nodup (hn.filter _)] at hl
  calc
    _ ≤ ((b.sites.filter r.support).length : ℝ) * ((2 ^ b.depth : ℕ) : ℝ) :=
      by exact_mod_cast r.witness_count b
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hl) (local_orientations hm (R.depth S m i))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem table_lengths (C : ℝ) (hm : ∀ i ∈ S.priority, 1 ≤ m i)
    (hs : ∀ i ∈ S.priority, ((rowSupport (S.row i)).card : ℝ) ≤ C * (m i : ℝ)^3) :
    ∀ i ∈ S.priority, (((S.row i).table (R.D S m i) []).length : ℝ) ≤
      (8*C) * (m i : ℝ)^5 := by
  intro i hi
  refine (R.table_length S m i (hm i hi)).trans ?_
  refine (mul_le_mul_of_nonneg_right (hs i hi) (by positivity)).trans_eq ?_
  ring

theorem individual (i : I) (hm : 1 ≤ m i) (hs : (rowSupport (S.row i)).card ≤ m i) :
    (((S.row i).table (R.D S m i) []).length : ℝ) ≤ 8 * (m i : ℝ)^3 := by
  refine (R.table_length S m i hm).trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans_eq ?_
  ring

#print axioms intro
#print axioms table_lengths
#print axioms individual

end LabelTree.Realization
