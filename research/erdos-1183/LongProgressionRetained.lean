import LongProgressionThreshold
import LongProgressionOffers

/-!
# All retained levels on a long window

The same shorter-window hypothesis holds for every piece.
A complete partition exists for each candidate, so no choice of
bands, coefficients or progressions remains in the statement.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotRegular
open scoped Classical
noncomputable section
namespace LongProgression

variable {H : Candidate} {I : Window} {θ : Params} {T D : Finset ℤ}
    {Y : Finset (Finset H.carrier)} {F G : Profile → ℝ} {P : Profile}
    {a : ℤ} {b : Bool} {w : Signs} {k d K : ℕ} {C : ℝ}

theorem error_nonneg : 0 ≤ error shape := by
  unfold error
  exact mul_nonneg (mul_nonneg shape.pos.le (by norm_num)) (series_nonneg _)

theorem retained (hK : Ready θ K) (hi : I.valid D T)
    (hk : K ≤ k) (ht : Run T k a d) (hc : 0 ≤ C)
    (ha : H.Admissible I.l I.n (masked T b w)) (hg : RegularAt F G (r₀ θ) P)
    (ih : Prior θ K C D P (orbit G P) b I)
    (hy : Y ⊆ WeightedPoset.ideals H.carrier)
    (h : ∀ J ∈ Y, ∃ j, Kept H J j θ T a k d P b w) :
    (Y.card:ℝ) ≤ (error shape + C/2) * progCost θ k T.card * (I.move a).weight (orbit G P) := by
  obtain ⟨B,hB⟩ := complete_cells H (le_refl 1)
  obtain ⟨S,R,hR⟩ := complete_selection B
  obtain ⟨Z,hz⟩ := plan hy h hB (R := R) hR
  obtain ⟨M,hm,hg'⟩ := hK.giant
  obtain ⟨u,hu⟩ := hz.prices ht hk hm hg'
  have he := hz.counted ha (ht.first ((by decide : 0 < 2).trans_le (hK.large.trans hk)))
    (by norm_num [shape] : 12 ≤ shape.C)
  have hb := hu.half hi hk hc ha hg ih hK.contract
  refine he.trans ?_
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Window.length_le hg.one_le (I.move a))
    (mul_nonneg error_nonneg (term_nonneg _ _ _))) hb

#print axioms retained
end LongProgression
