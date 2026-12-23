import LabelTreeCoverage
import StageLawRectangle

/-!
# Compatibility of tagged classes with a full rectangle

The labels on a schedule may be names for the observed classes rather
than the tags themselves. On each tested stage, recode the tags using
their observed names. A class absent from the rectangle is given an
arbitrary name. This recoding can only merge classes, so distinctness
of the recoded names is sufficient for the same product estimate.
-/

set_option autoImplicit false
open Finset StageRaw StageLaw
open scoped Classical
noncomputable section

namespace LabelTree

private theorem recode {I α Q : Type} [Nonempty Q] (f : I → α) (g : I → Q)
    (h : ∀ u v, f u = f v → g u = g v) :
    ∃ r : α → Q, ∀ u, r (f u) = g u := by
  let r := fun a => if ha : ∃ v, f v = a then g ha.choose else Classical.choice ‹Nonempty Q›
  refine ⟨r,fun u => ?_⟩
  have hu : ∃ v, f v = f u := ⟨u,rfl⟩
  unfold r
  rw [dif_pos hu]
  exact h _ _ hu.choose_spec

theorem recode_covers {V α B Q : Type} {q : V → α} {b : V → B} {τ d : ℝ}
    (h : Signing.Covers q b τ d) (r : α → Q) : Signing.Covers (r ∘ q) b τ d := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (fun T ht => h T (fun _ hx _ hy he => ht hx hy (congrArg r he)))

namespace Realization

variable {V L α D Q : Type} [LinearOrder V] [Nonempty Q] {U : ℝ → L → α} {f : V → L}
  (R : Realization (levels (fun r v => U r (f v)))) {x d k m M : ℕ}

/-- A one-way implication on this rectangle is all that is needed. -/
theorem compatible (P : Program V) (S : WindowMoment.Schedule D Q d k)
    (hu : Nested U) (hc : Cheap M) (hm : M ≤ m)
    (hq : ∀ j ∈ P.stages, ∀ (i : Fin d) (l : Fin k) (i' : Fin d) (l' : Fin k),
      readClass U f m j (P.index j (x+i.val+l.val*d)) =
      readClass U f m j (P.index j (x+i'.val+l'.val*d)) →
        S.label j i l = S.label j i' l') : P.Compatible S R.p M m x := by
  constructor
  intro j hj
  let key := readClass U f m j
  let z := fun a : Fin d × Fin k => P.index j (x+a.1.val+a.2.val*d)
  obtain ⟨r,hr⟩ := recode (fun a => key (z a)) (fun a => S.label j a.1 a.2)
    (fun a b => hq j hj a.1 a.2 b.1 b.2)
  refine ⟨r ∘ key,recode_covers (R.class_covers hu hc hm j) r,?_⟩
  intro i l i' l' e
  exact (hr (i,l)).symm.trans (e.trans (hr (i',l')))

end Realization

#print axioms recode_covers
#print axioms Realization.compatible

end LabelTree
