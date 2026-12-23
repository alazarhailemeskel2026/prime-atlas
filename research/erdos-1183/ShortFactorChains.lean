import ShortFactorTests
import ShortFactorPair
import LevelProductChains
import Mathlib.Data.Fintype.BigOperators

/-!
# Chain restrictions from the three tests on available sites

If all ideal weights, after a common shift, lie in a set passing the
three carrier tests, then every family of pairwise cross-incomparable
nonempty chains satisfies the truncated-size bound. No two such chains
can both have length r³. Neither the chain family nor its size needs
to be fixed before the tests.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset WeightedPoset LevelProduct LevelProduct.Chains
open scoped Pointwise
variable {P ι : Type} [PartialOrder P] [Fintype P] [Fintype ι] {G : ι → Finset P}
variable {X H M ℓ r : ℕ} {Y : Finset ℤ} {s : ℤ} {a : P → ℕ} {η : ℝ}

/-- The full sumset, as a finset, is available after an integer shift. -/
theorem chain_factors (hg : System G) (ha : ∀ x, 0 < a x)
    (hy : (ideals P).image (rank s a) ⊆ Y) :
    ∃ (u : ℤ) (E : ι → Finset ℕ),
      (∀ i, 0 ∈ E i ∧ (E i).card = (G i).card + 1) ∧
      ∀ x ∈ ∑ i, E i, u + (x : ℤ) ∈ Y := by
  obtain ⟨u,E,he,_,hs⟩ := hg.products a ha s
  refine ⟨u,E,he,?_⟩
  intro x hx
  obtain ⟨f,hf,rfl⟩ := realize hx
  exact hy (hs f (fun i => hf i (mem_univ _)))

/-- The truncated sum bound for an arbitrary cross-incomparable chain family. -/
theorem chain_truncation (hη : 0 < η) (hη' : η ≤ 1) (ht : (32/η)^5 ≤ (X : ℝ))
    (hsafe : ¬ CarrierCount.Failure X ⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊
      ⌊(X : ℝ) ^ (26/25 : ℝ)⌋₊ ⌈η * X / 2⌉₊ r Y)
    (hg : System G) (ha : ∀ x, 0 < a x) (hy : (ideals P).image (rank s a) ⊆ Y) :
    (∑ i, min (G i).card (⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊-1)) ≤ ⌊η * X⌋₊ := by
  obtain ⟨u,E,he,h⟩ := chain_factors hg ha hy
  have hh := truncation hη hη' ht hsafe (I := univ) (E := E)
    (fun i _ => (he i).1) h
  simpa only [fun i => (he i).2, Nat.add_sub_cancel] using hh

/-- Two cross-incomparable chains cannot both have size r³. -/
theorem chain_pair {C D : Finset P} (hr : 0 < r)
    (hsafe : ¬ CarrierCount.Failure X H M ℓ r Y)
    (ha : ∀ x, 0 < a x) (hy : (ideals P).image (rank s a) ⊆ Y)
    (hc : Chain C) (hd : Chain D) (hp : Parallel C D) (hC : r^3 ≤ C.card) :
    D.card < r^3 := by
  by_contra hD
  have hr' : 0 < r^3 := Nat.pow_pos hr
  let G : Bool → Finset P := fun b => cond b C D
  have hg : System G := by
    constructor
    · intro i
      cases i
      · exact card_pos.mp (hr'.trans_le (le_of_not_gt hD))
      · exact card_pos.mp (hr'.trans_le hC)
    · intro i
      cases i
      · exact hd
      · exact hc
    · intro i j hij
      cases i <;> cases j
      · exact False.elim (hij rfl)
      · exact hp.symm
      · exact hp
      · exact False.elim (hij rfl)
  obtain ⟨u,E,he,h⟩ := chain_factors hg ha hy
  rw [Fintype.sum_bool] at h
  have hA : r ≤ (E true).card := by
    rw [(he true).2]
    have hr'' : r ≤ r^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hr (show 1 ≤ 3 by decide)
    exact hr''.trans (hC.trans (Nat.le_succ _))
  have hB := pair_lt_cube hsafe hr (he true).1 (he false).1 hA h
  rw [(he false).2] at hB
  exact hD (lt_of_le_of_lt (Nat.le_succ _) hB)

#print axioms chain_factors
#print axioms chain_truncation
#print axioms chain_pair
end ShortFactor
