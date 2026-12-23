import LabelTreeCompatible
import LabelTreeWindow
import LabelTreeSlow
import RealizedLabelsGeometry

/-!
# The stage kernel for a realized ordinary window

For each stage the program reads the site of the same integer in
the rectangle. The collision relation recorded by the schedule is
used unchanged for the monitor tests and the stage price. This
argument includes every start, even if it will be discarded later.
-/

set_option autoImplicit false
open RealizedLabels StageRaw StageLaw
open scoped Classical
noncomputable section

namespace LabelTree.Realization

variable {σ γ D Y : Type} [Fintype σ] [Nonempty Y]
  {N x d k m M₀ : ℕ} {L : ℝ}
  {S : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}
  {F : GeoLabel.Aux (Slow S M)} {Q B : ℕ → ℕ}
  {W : WindowMoment.Schedule D Y d k}
  [LinearOrder (StageSites N (slow S M))]
  (R : Realization (levels (projected S M
    (Prod.fst : StageSites N (slow S M) → Sites N (slow S M)))))

theorem matches_compatible (P : Program (StageSites N (slow S M)))
    (h : Matches S M F Q B N x m L W) (hc : Cheap M₀) (hm : M₀ ≤ m)
    (hf : ∀ j ∈ P.stages, ∀ n < N, P.index j n = stage N (slow S M) Q B j n) :
    P.Compatible W R.p M₀ m x := by
  have hu : Nested (upper (N := N) S M) := fun _ _ e _ _ => upper_mono S M e
  refine R.compatible (U := upper (N := N) S M) (f := Prod.fst) P W hu hc hm ?_
  intro j hj i l i' l' e
  have hi : x + i.val + l.val*d < N := position_lt h.fit i l
  have hi' : x + i'.val + l'.val*d < N := position_lt h.fit i' l'
  rw [hf j hj _ hi,hf j hj _ hi'] at e
  have he := LabelTree.potential_eq (slow S M) Q B (upper (N := N) S M)
    (hc.positive.trans hm) j
  rw [he,he] at e
  exact (h.potential_eq j i i' l l').mpr e

omit [Nonempty Y] in
theorem matches_rectangle (P : Program (StageSites N (slow S M)))
    (h : Matches S M F Q B N x m L W) (hc : Cheap M₀) (hm : M₀ ≤ m)
    (hf : ∀ j ∈ P.stages, ∀ n < N, P.index j n = stage N (slow S M) Q B j n)
    (hd : 0 < d) (hk : 0 < k) : P.Compatible W R.p M₀ m x := by
  letI : Nonempty Y := ⟨W.label 0 ⟨0,hd⟩ ⟨0,hk⟩⟩
  exact R.matches_compatible P h hc hm hf

#print axioms matches_compatible
#print axioms matches_rectangle

end LabelTree.Realization
