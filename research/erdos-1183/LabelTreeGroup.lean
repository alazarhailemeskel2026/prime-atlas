import LabelTreeUpper
import LabelTreeClass
import LabelPrefixGroup

/-!
# Blocks of cubic-prefix records

Projecting a site back to its slow letter preserves the upper-letter
test at every real cutoff. Single-block and separation assumptions are
made only on the slow words. They then hold at every stage, using the
same tree, with no additional condition on the divisor classifications.
-/

set_option autoImplicit false
open Finset StageRaw
open scoped Classical
noncomputable section

namespace LabelTree

variable {V L W X α : Type} {N m i j : ℕ} {U : ℝ → L → α}
  {K : LabelPrefix.Keys L V N} {F : LabelPrefix.Family K W X}

/-- Only the allowed positions need to be in one upper-letter class. -/
def Confined (G : LabelPrefix.Group F) (U : ℝ → L → α) (m : ℕ) : Prop :=
  ∀ a : X, G.select (F.base a) → ∀ z ∈ G.placed (F.base a), ∀ t ∈ G.placed (F.base a),
    U (introCut m) (F.letter (F.base a) z) = U (introCut m) (F.letter (F.base a) t)

/-- Separation uses the unrounded threshold on the slow record. -/
def Distinct (G : LabelPrefix.Group F) (U : ℝ → L → α) (m : ℕ) : Prop :=
  ∀ a : X, G.select (F.base a) →
    Set.InjOn (fun z => U ((m : ℝ) ^ (0.80 : ℝ)) (F.letter (F.base a) z))
      (G.placed (F.base a))

variable [Fintype X] {G : LabelPrefix.Group F} {u v : V}

/-- Forgetting the prefix recovers the letter at a placed position. -/
theorem locate {w : F.Record i} (hu : u ∈ G.anchor w) :
    ∃ z ∈ G.placed (F.root w), F.value w z = u ∧ K.forget u = F.letter (F.root w) z := by
  obtain ⟨z,hz,rfl⟩ := G.mem_anchor.mp hu
  exact ⟨z,hz,rfl,F.forget_value _ (G.mem_placed.mp hz).1⟩

theorem Confined.anchor (h : Confined G U m) {w : F.Record i} (hw : w ∈ G.R i)
    (hu : u ∈ G.anchor w) (hv : v ∈ G.anchor w) :
    U (introCut m) (K.forget u) = U (introCut m) (K.forget v) := by
  obtain ⟨z,hz,_,he⟩ := locate hu
  obtain ⟨t,ht,_,he'⟩ := locate hv
  rw [he,he']
  exact h (F.rep w) (G.mem_R.mp hw) z hz t ht

theorem Distinct.anchor (h : Distinct G U m) {w : F.Record i} (hw : w ∈ G.R i) :
    Set.InjOn (fun v => U ((m : ℝ) ^ (0.80 : ℝ)) (K.forget v)) (G.anchor w) := by
  intro x hx y hy e
  obtain ⟨z,hz,hx',he⟩ := locate (u := x) hx
  obtain ⟨t,ht,hy',he'⟩ := locate (u := y) hy
  change U _ (K.forget x) = U _ (K.forget y) at e
  rw [he,he'] at e
  have hzt : z = t := h (F.rep w) (G.mem_R.mp hw) hz ht e
  exact hx'.symm.trans ((congrArg (F.value w) hzt).trans hy')

theorem Distinct.read_inj (h : Distinct G U m) {w : F.Record i} (hw : w ∈ G.R i) :
    Set.InjOn (readClass U K.forget m i) (G.anchor w) :=
  class_inj U K.forget m i (h.anchor hw)

namespace Realization

variable [LinearOrder V] (R : Realization (levels (fun r v => U r (K.forget v))))
  {T : Finset V}

theorem record_block (hu : Nested U) (h : Confined G U m)
    {w : F.Record i} (hw : w ∈ G.R i) :
    ∀ x ∈ G.anchor w, ∀ y ∈ G.anchor w,
      R.p (introCut m) x = R.p (introCut m) y :=
  fun _ hx _ hy => R.same (pullback hu K.forget) le_rfl (h.anchor hw hx hy)

theorem class_test (hu : Nested U) (hm : 1 ≤ m) (i : ℕ) :
    (m : ℝ) ^ (0.76 : ℝ) / 2 ≤ ((2^i : ℕ) : ℝ) ∨
      ∀ u v, R.p ((m : ℝ) ^ (0.80 : ℝ) / 4) u = R.p ((m : ℝ) ^ (0.80 : ℝ) / 4) v →
        readClass U K.forget m i u = readClass U K.forget m i v := by
  by_cases h : ((2^i : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.76 : ℝ)
  · exact Or.inr (fun u v he =>
      (early_class U K.forget m i h u v).mpr (R.quarter (pullback hu K.forget) hm he))
  · exact Or.inl (le_trans (half_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (le_of_not_ge h))

theorem through_block (hu : Nested U) (h : Confined G U m) (v : V)
    (ht : ∀ u ∈ T, ∃ w ∈ G.through i v, u ∈ G.anchor w) :
    ∀ u ∈ T, ∀ y ∈ T, R.p (introCut m) u = R.p (introCut m) y := by
  have same_v (u : V) (hu' : u ∈ T) : R.p (introCut m) u = R.p (introCut m) v := by
    obtain ⟨w,hw,hx⟩ := ht _ hu'
    obtain ⟨hr,hv⟩ := G.mem_through.mp hw
    exact R.record_block hu h hr u hx v hv
  exact fun u hx y hy => (same_v u hx).trans (same_v y hy).symm

theorem record_separated (hu : Nested U) (hm : 1 ≤ m) (h : Distinct G U m)
    {w : F.Record i} (hw : w ∈ G.R i) (ht : T ⊆ G.anchor w) :
    SeparatedAt R.p (2^i) m T := by
  refine R.separated (pullback hu K.forget) hm (Or.inr ?_)
  exact fun _ hx _ hy e => h.anchor hw (ht hx) (ht hy) e

end Realization

#print axioms Confined.anchor
#print axioms Distinct.read_inj
#print axioms Realization.class_test
#print axioms Realization.through_block
#print axioms Realization.record_separated

end LabelTree
