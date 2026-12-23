import PilotRegularProjections
import PilotRegularCosts
import MaskInductionGroups

/-!
# Weight selection and grouped packing

For a fixed scale set a single stationary cost works for every admissible
family of projected cells, including families selected after seeing the
signs. The hypothesis on each group involves only its cell lengths,
level overlap, and bound on exceptional atoms. Family.grouped is the
exact packing input of the recursive and weighted mask estimates.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open PilotTransfer MaskInduction LevelProduct

namespace Cells

variable {P : Type} [Fintype P] [PartialOrder P] {a : P → ℕ}
  {f : ℕ → Cell P} {s : ℤ} {I : Window} {θ : Params} {c : Scale}
  {F G : Profile → ℝ} {Q : Profile} {L : Family} {label : ℕ → ℕ}

/-- Each piece uses its own actual persistent support, with no cost for
the number of shifts in the original mask. -/
theorem grouped (h₀ : I.l ≤ s) (h₁ : s + WeightedPoset.mass a univ < I.l + I.n)
    (hg : RegularAt F G (r₀ θ) Q) (hC : 21172 ≤ c.C)
    (hJ : ∀ i ∈ L.ids, (L.atId i).J = moving a s (f i))
    (hU : ∀ i ∈ L.ids, supp (L.atId i).F.H ⊆ supportZ a (f i).H)
    (h : ∀ b, Data a (L.ids.filter fun i => label i = b) f b) :
    L.grouped θ c I (orbit G Q) label := by
  intro b x e he
  have he' : ∀ i ∈ L.ids.filter (fun i => label i = b), e i ∈ supportZ a (f i).H :=
    fun i hi => hU i (mem_filter.mp hi).1 (he i hi)
  apply le_trans _ ((h b).packed h₀ h₁ hg hC x e he')
  apply sum_le_sum
  intro i hi
  dsimp only
  rw [hJ i (mem_filter.mp hi).1]

end Cells

/-- The parameter choice in the mask induction gives the stated mean
and an admissible translated cost on every profile. -/
theorem mask_weight {S : DefectSystem} {X : Pilot} {J : Finset ℕ}
    (hs : X.Stationary) (ht : S.Law X) (hj : ∀ j ∈ J, S.Large j) :
    X.expect (cost (S.weight J) (r₀ S.θ)) ≤ meanCost S.ε S.θ (r₀ S.θ) ∧
      ∀ Q, RegularAt (S.weight J) (cost (S.weight J) (r₀ S.θ)) (r₀ S.θ) Q :=
  pilot_weights hs ht hj (Nat.cast_pos.mp (r₀_pos S.θ))

#print axioms Cells.grouped
#print axioms mask_weight
end PilotRegular
