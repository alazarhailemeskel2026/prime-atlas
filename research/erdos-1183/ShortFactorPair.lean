import CarrierCountTests
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# The third carrier test for two independent factors

A pair of factors A and B with |A| ≥ r and |B| ≥ r³ contains two
r-element subfactors E and F with all r² sums distinct. The choice
retains zero in both factors, so no extra translation is necessary.
The sharper threshold |B| > r²(r−1) suffices.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset
open scoped Pointwise
variable {A B E : Finset ℕ} {r : ℕ}

/-- Extend a family of disjoint translates of E, starting at zero. -/
theorem pack (he : 0 ∈ E) (hb : 0 ∈ B) {k : ℕ} (hk : E.card^2 * k < B.card) :
    ∃ F ⊆ B, 0 ∈ F ∧ F.card = k+1 ∧ (E + F).card = E.card * F.card := by
  induction k with
  | zero =>
    exact ⟨{0},singleton_subset_iff.mpr hb,mem_singleton_self _,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨F,hf,hf0,hc,hs⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ k)) hk)
    let D := ((E ×ˢ E) ×ˢ F).image fun p => p.1.1 + p.2 - p.1.2
    have hd : D.card < B.card := by
      apply lt_of_le_of_lt card_image_le
      rw [card_product,card_product,hc]
      rwa [sq] at hk
    obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card hd
    have hyf : y ∉ F := by
      intro h
      apply hn
      exact mem_image.mpr ⟨((0,0),y),mem_product.mpr ⟨mem_product.mpr ⟨he,he⟩,h⟩,
        by simp⟩
    have hdis : Disjoint (E + {y}) (E + F) := by
      refine disjoint_left.mpr ?_
      intro x h₁ h₂
      obtain ⟨a,ha,z,hz,rfl⟩ := mem_add.mp h₁
      obtain ⟨b,hb',f,hf',heq⟩ := mem_add.mp h₂
      have hz' := mem_singleton.mp hz
      apply hn
      refine mem_image.mpr ⟨((b,a),f),mem_product.mpr ⟨mem_product.mpr ⟨hb',ha⟩,hf'⟩,?_⟩
      change b + f - a = y
      omega
    refine ⟨insert y F,insert_subset hy hf, mem_insert_of_mem hf0,?_,?_⟩
    · rw [card_insert_of_notMem hyf,hc]
    · rw [card_insert_of_notMem hyf, ← singleton_union, add_union,
        card_union_of_disjoint hdis, card_add_singleton,hs]
      ring

/-- Select a rectangle retaining both zero entries. -/
theorem rectangle (hr : 0 < r) (ha : 0 ∈ A) (hb : 0 ∈ B)
    (hA : r ≤ A.card) (hB : r^2 * (r-1) < B.card) :
    ∃ E ⊆ A, ∃ F ⊆ B, 0 ∈ E ∧ 0 ∈ F ∧ E.card = r ∧ F.card = r ∧
      (E+F).card = r^2 := by
  obtain ⟨E,hE,he,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ha)
    (by rw [card_singleton]; exact hr) hA
  have he0 := singleton_subset_iff.mp hE
  obtain ⟨F,hf,hf0,hc',hs⟩ := pack he0 hb (k := r-1) (by rwa [hc])
  rw [Nat.sub_add_cancel hr] at hc'
  exact ⟨E,he,F,hf,he0,hf0,hc,hc',by rw [hs,hc,hc',sq]⟩

/-- If the third carrier test is passed, two factors jointly present
in the carrier cannot both have the specified sizes. -/
theorem pair_bound {X H M ℓ : ℕ} {Y : Finset ℤ} {u : ℤ}
    (hsafe : ¬ CarrierCount.Failure X H M ℓ r Y)
    (hr : 0 < r) (ha : 0 ∈ A) (hb : 0 ∈ B) (hA : r ≤ A.card)
    (hy : ∀ x ∈ A+B, u + (x : ℤ) ∈ Y) : B.card ≤ r^2 * (r-1) := by
  by_contra h
  obtain ⟨E,he,F,hf,he0,hf0,hc,hc',hs⟩ := rectangle hr ha hb hA (lt_of_not_ge h)
  apply hsafe
  refine Or.inr (Or.inr ⟨CarrierCount.translate u (E+F),?_,
    ⟨u,E,F,he0,hf0,hc,hc',hs,rfl⟩⟩)
  intro y hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
  exact hy _ (add_subset_add he hf hx)

/-- An asymmetric form of the two-chain size bound. -/
theorem pair_lt_cube {X H M ℓ : ℕ} {Y : Finset ℤ} {u : ℤ}
    (hsafe : ¬ CarrierCount.Failure X H M ℓ r Y)
    (hr : 0 < r) (ha : 0 ∈ A) (hb : 0 ∈ B) (hA : r ≤ A.card)
    (hy : ∀ x ∈ A+B, u + (x : ℤ) ∈ Y) : B.card < r^3 := by
  apply lt_of_le_of_lt (pair_bound hsafe hr ha hb hA hy)
  rw [show r^3 = r^2 * r by ring]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hr)

#print axioms pack
#print axioms rectangle
#print axioms pair_bound
#print axioms pair_lt_cube
end ShortFactor
