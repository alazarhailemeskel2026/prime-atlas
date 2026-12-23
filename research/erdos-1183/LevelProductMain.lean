import LevelProductBounds
import LevelProductParity
import LevelProductSpacing
import LevelProductCompose
import LevelProductChains
import LevelProductSlices
import LevelProductRefinement

/-!
# Partition of weighted ideal levels

This module collects the product partition, charging, spacing and
projection results for a finite poset. The parent cell is any nonempty
closed interval of ordinary levels. The partition and its charges are
independent of the weights. Strict positivity is used for the size of
rank supports.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [Fintype P] [PartialOrder P]
variable {c : Cell P} {p : Leaf P} {S : Finset (Leaf P)}

namespace Partition
variable (h : Partition c S)
include h

theorem support_translate (hp : p ∈ S) {a : P → ℕ} {x y : ℤ}
    (hx : x ∈ supportZ a c.H) (hy : y ∈ supportZ a (p.extra c)) :
    (mass a (Pre p.cell.H c.H) : ℤ) + x + y ∈ supportZ a p.cell.H :=
  central_translate c.H_convex (h.inside hp).persistent hx hy

theorem spaced (hp : p ∈ S) (a : P → ℕ) (ha : ∀ x, 0 < a x)
    {T X : Finset ℤ} {g θ : ℝ} (hX : X ⊆ sums T (supportZ a c.H)) (hx : Spaced X g)
    (hg : 0 < g) (hm : 0 < X.card) (hsmall : (mass a (p.extra c) : ℝ) ≤ θ * g * X.card) :
    (p.extra c).card + 1 ≤ (supportZ a (p.extra c)).card ∧
    ((supportZ a (p.extra c)).card : ℝ) ≤
      (1 / (X.card : ℝ) + θ) * (sums T (supportZ a p.cell.H)).card :=
  spaced_support a ha c.H_convex (h.inside hp).persistent hX hx hg hm hsmall

theorem slice_projection (hp : p ∈ S) {y : Finset P × Finset P} (hy : y ∈ p.cell.slice) :
    p.cell.H ∪ spread (U p.cell.Q y.2.card) ⊆ U P (p.cell.row y).card ∧
    p.h * J (U p.cell.Q y.2.card) ≤ J (U P (p.cell.row y).card) := by
  obtain ⟨⟨hi,hk⟩,ht⟩ := Cell.mem_slice.mp hy
  have hf := Cell.terminal_product (h.terminal _ hp)
  rw [← hf.fill_card hi hk] at ht
  exact ⟨hf.combined_active hi hk (Cell.H_active ht),
    hf.projected_count hi hk (Cell.H_active ht)⟩

theorem slice_mask (hp : p ∈ S) {a : P → ℕ} {s b z : ℤ} {T : Finset ℤ} {Y : Set ℤ}
    (htest : ∀ I ∈ ideals P, ∀ t ∈ T, rank s a I + t ∈ Y)
    {E : Finset P} (he : E ∈ localIdeals p.cell.Q)
    (hz : z ∈ sums T (supportZ a p.cell.H)) :
    rank s a (A P p.cell.lo) + b + mass a E + (z-b) ∈ Y :=
  (Cell.terminal_product (h.terminal _ hp)).rebase htest he hz

end Partition

/-- Terminal products with a common choice of paths satisfying all charges. -/
theorem partition (c : Cell P) :
    Factor c.base c.ceiling c.H c.Q₀ ∧
    ∃ S : Finset (Leaf P), Charged c S ∧
      (∀ t, c.At t → ∃! p, p ∈ S ∧ p.cell.At t) ∧
      (∀ p ∈ S, c.H ⊆ p.cell.H ∧
        Factor (A P p.cell.lo) (B P p.cell.hi) p.cell.H p.cell.Q ∧
        p.Ψ ≤ p.h ^ 8 ∧
        Real.log (p.Ψ : ℝ) ≤
          4 * Real.log (1 + (p.cell.H.card : ℝ)) + 4 * ((p.extra c).card : ℝ)) ∧
      (∑ p ∈ S, 1 / (p.Ψ : ℝ)) ≤ 4 ∧
      (∑ p ∈ S, 1 / (p.h : ℝ)^8) ≤ 4 ∧
      S.card ≤ 4 * D P ^ 8 ∧
      (band P c.lo c.hi).card = ∑ p ∈ S, p.cell.slice.card := by
  have h := leaves_charged c
  have h₀ := h.toPartition
  exact ⟨c.central_product,leaves c,h,fun _ ht => h₀.exactly_one ht,
    fun _ hp => ⟨(h₀.inside hp).persistent,Cell.terminal_product (h₀.terminal _ hp),
      h₀.psi_le hp,h₀.log_psi hp⟩,h.reciprocal_psi,h.reciprocal_h,h.card_all,h₀.card_slices⟩

#print axioms Partition.support_translate
#print axioms Partition.spaced
#print axioms Partition.slice_projection
#print axioms Partition.slice_mask
#print axioms partition

end LevelProduct
