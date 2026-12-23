import LongProgressionRows
import LongProgressionShort

/-!
# Partition into short, removed and retained levels

This partition is valid for every admissible candidate. Its first
two costs are functions only of the sampled signs and the predetermined
tests. All remaining ideals have a valid top-band witness.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace LongProgression

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν : ℝ}
    {P : Profile} {T D : Finset ℤ} {a : ℤ} {q m M k d : ℕ} {z : Signs}
    {A : ℝ} {H : Candidate} {I : Window}

theorem Rows.split (h : Rows S Λ c ν P T D a q m M k d A I)
    (ha : H.Admissible I.l I.n (masked T S.b z))
    (hi : 0 < I.n) (hq : 2 ≤ q) (hn : q^41 < I.n) :
    ∃ Y ⊆ WeightedPoset.ideals H.carrier,
      (H.size:ℝ) ≤ direct (tiny I q hi hq) T S.b z + totals S Λ ν P T a q M k I z +
        Y.card ∧
      ∀ J ∈ Y, ∃ j, Kept H J j S.θ T a k d P S.b z := by
  let U := WeightedPoset.ideals H.carrier
  let small := fun J => activeMass H J ≤ q^40
  let drop := fun J => marked S Λ ν P T a q M (progCost S.θ k T.card)
    z (center H J) (largest H J)
  let V := U.filter fun J => ¬small J
  let Y := V.filter fun J => ¬drop J
  have hv : V ⊆ U := filter_subset _ _
  have hy : Y ⊆ U := (filter_subset _ _).trans hv
  have h₁ : ((U.filter small).card:ℝ) ≤ direct (tiny I q hi hq) T S.b z := by
    have hp : H.Admissible (tiny I q hi hq).base.l (tiny I q hi hq).base.n
        (masked T S.b z) := ha
    have hh := count_short (G := tiny I q hi hq) hp
      (filter_subset small U) (fun J hJ =>
        (show activeMass H J ≤ q^40 from (mem_filter.mp hJ).2).trans (tiny_length hi hq hn).1.ge)
    unfold direct maskMax
    exact_mod_cast hh
  have h₂ := h.removed ha (V.filter drop) ((filter_subset _ _).trans hv)
    (fun J hJ => lt_of_not_ge (mem_filter.mp (mem_filter.mp hJ).1).2)
    (fun J hJ => (mem_filter.mp hJ).2)
  have he : H.size = (U.filter small).card + (V.filter drop).card + Y.card := by
    rw [add_assoc]
    exact ((filter_card_add_filter_neg_card_eq_card (s := U) small).symm.trans
      (congrArg ((U.filter small).card + ·)
        (filter_card_add_filter_neg_card_eq_card (s := V) drop).symm))
  refine ⟨Y,hy,?_,fun J hJ => h.kept ha (hy hJ) (mem_filter.mp hJ).2⟩
  rw [he,Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add h₁ h₂) le_rfl

#print axioms Rows.split
end LongProgression
