import LabelTreeBlocks

/-!
# Passing from upper letters to dyadic block codes

A real-indexed family of upper letters is sampled at dyadic integers.
The ordered codes preserve all equalities at the next dyadic integer.
For the separation test they refine the m^0.80 classes. For coverage
they coarsen the 2m^1.001 classes. These statements also apply to
sites obtained by forgetting the cubic prefix of a larger letter.
-/

set_option autoImplicit false
open Finset StageRaw
open scoped Classical
noncomputable section

namespace LabelTree

variable {V L α : Type} {Q : ℝ → V → α}

def levels (Q : ℝ → V → α) : ℕ → V → α := fun j => Q ((2 ^ j : ℕ) : ℝ)

theorem levels_coarsen (hq : Nested Q) : Coarsens (levels Q) := by
  intro j k hj v w e
  exact hq _ _ (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hj)) v w e

theorem pullback {U : ℝ → L → α} (hu : Nested U) (f : V → L) :
    Nested (fun r v => U r (f v)) :=
  fun r s h v w => hu r s h (f v) (f w)

/-- One common ordered realization for every stage. -/
theorem upper_exists [Fintype V] (hq : Nested Q) :
    ∃ o : LinearOrder V, letI := o; Nonempty (Realization (levels Q)) :=
  realization_exists (levels_coarsen hq)

namespace Realization

variable [LinearOrder V] (R : Realization (levels Q))
  {r s : ℝ} {x y : V} {m n : ℕ} {S : Finset V}

theorem code (r : ℝ) (v w : V) : R.p r v = R.p r w ↔ Q (dyad r) v = Q (dyad r) w :=
  R.code_iff _ _ _

theorem same (hq : Nested Q) (h : r ≤ s) (he : Q r x = Q r y) :
    R.p s x = R.p s y :=
  (R.code s x y).mpr (hq _ _ (h.trans (le_dyad _)) _ _ he)

theorem refines (hq : Nested Q) (h : dyad r ≤ s) (he : R.p r x = R.p r y) :
    Q s x = Q s y :=
  hq _ _ h _ _ ((R.code r x y).mp he)

theorem quarter (hq : Nested Q) (hm : 1 ≤ m)
    (he : R.p ((m : ℝ) ^ (0.80 : ℝ) / 4) x = R.p ((m : ℝ) ^ (0.80 : ℝ) / 4) y) :
    Q ((m : ℝ) ^ (0.80 : ℝ)) x = Q ((m : ℝ) ^ (0.80 : ℝ)) y :=
  R.refines hq (dyad_quarter (Real.one_le_rpow (by exact_mod_cast hm) (by norm_num))) he

/-- Both the singleton option and separation by upper classes. -/
theorem separated (hq : Nested Q) (hm : 1 ≤ m)
    (hs : (m : ℝ) ^ (0.76 : ℝ) / 2 ≤ n ∨
      Set.InjOn (Q ((m : ℝ) ^ (0.80 : ℝ))) S) : SeparatedAt R.p n m S := by
  rcases hs with h|h
  · exact Or.inl h
  · exact Or.inr (fun _ hx _ hy e => h hx hy (R.quarter hq hm e))

/-- A common anchor covers a list even when the anchor is omitted. -/
theorem anchored (hq : Nested Q) (v : V) (hr : r ≤ introCut m)
    (hh : ∀ u ∈ S, Q r u = Q r v) :
    ∀ u ∈ S, ∀ w ∈ S, R.p (introCut m) u = R.p (introCut m) w :=
  fun u hu w hw => R.same hq hr ((hh u hu).trans (hh w hw).symm)

end Realization

#print axioms upper_exists
#print axioms Realization.separated
#print axioms Realization.anchored

end LabelTree
