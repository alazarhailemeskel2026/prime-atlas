import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Classes used to separate rows and mark earlier draws

At an early stage the class records the upper part of the slow letter.
Later it is the full current site. The stage condition is written in
powers, so the choice is uniform at the real cutoff, including equality.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace LabelTree

variable {V L α : Type} (U : ℝ → L → α) (f : V → L) (m i : ℕ)

/-- The two alternatives of the stage-class formula in Section 18. -/
def readClass (u : V) : α ⊕ V :=
  if ((2^i : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.76 : ℝ)
  then Sum.inl (U ((m : ℝ) ^ (0.80 : ℝ)) (f u))
  else Sum.inr u

theorem early_class (h : ((2^i : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.76 : ℝ)) (u v : V) :
    readClass U f m i u = readClass U f m i v ↔
      U ((m : ℝ) ^ (0.80 : ℝ)) (f u) = U ((m : ℝ) ^ (0.80 : ℝ)) (f v) := by
  simp only [readClass,if_pos h,Sum.inl.injEq]

theorem late_class (h : ¬ ((2^i : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.76 : ℝ)) (u v : V) :
    readClass U f m i u = readClass U f m i v ↔ u = v := by
  simp only [readClass,if_neg h,Sum.inr.injEq]

theorem recover_upper {u v : V} (he : readClass U f m i u = readClass U f m i v) :
    U ((m : ℝ) ^ (0.80 : ℝ)) (f u) = U ((m : ℝ) ^ (0.80 : ℝ)) (f v) := by
  by_cases h : ((2^i : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.76 : ℝ)
  · exact (early_class U f m i h _ _).mp he
  · rw [(late_class U f m i h _ _).mp he]

theorem class_inj {T : Set V} (hinj : Set.InjOn (fun u => U ((m : ℝ) ^ (0.80 : ℝ)) (f u)) T) :
    Set.InjOn (readClass U f m i) T :=
  fun _ hx _ hy he => hinj hx hy (recover_upper U f m i he)

#print axioms early_class
#print axioms late_class
#print axioms recover_upper
#print axioms class_inj

end LabelTree
