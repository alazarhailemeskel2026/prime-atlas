import CarrierCountTests
import Mathlib.Data.Real.Basic

/-!
# Finite union bound for the three carrier tests

We use an arbitrary nonnegative finite law on subsets of the carrier.
Only the containment probabilities of actual test sets are needed.
The displayed bound is exact as an inequality at every allowed scale,
before absorbing the middle term into the large-scale bound.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset
open scoped Classical
noncomputable section

/-- Finite law of the retained sites. Normalization plays no role in
the union bound and is left to the application. -/
structure Sample (Ω : Type) (A : Finset ℤ) where
  space : Finset Ω
  mass : Ω → ℝ
  sites : Ω → Finset ℤ
  positive : ∀ ω ∈ space, 0 ≤ mass ω
  subset : ∀ ω ∈ space, sites ω ⊆ A

namespace Sample

variable {Ω : Type} {A : Finset ℤ} (W : Sample Ω A)

/-- Probability of an event on the retained set. -/
def prob (p : Finset ℤ → Prop) : ℝ :=
  ∑ ω ∈ W.space, if p (W.sites ω) then W.mass ω else 0

def contains (U : Finset ℤ) : ℝ := W.prob (U ⊆ ·)

theorem mono {p q : Finset ℤ → Prop} (h : ∀ Y ⊆ A, p Y → q Y) :
    W.prob p ≤ W.prob q := by
  apply sum_le_sum
  intro ω hω
  by_cases hp : p (W.sites ω)
  · rw [if_pos hp, if_pos (h _ (W.subset ω hω) hp)]
  · rw [if_neg hp]
    split
    · exact W.positive ω hω
    · exact le_rfl

theorem or_le (p q : Finset ℤ → Prop) :
    W.prob (fun Y => p Y ∨ q Y) ≤ W.prob p + W.prob q := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω hω
  have hw := W.positive ω hω
  by_cases hp : p (W.sites ω) <;> by_cases hq : q (W.sites ω) <;>
    simp [hp,hq,hw]


theorem exists_le {α : Type} (D : Finset α) (p : α → Finset ℤ → Prop) :
    W.prob (fun Y => ∃ i ∈ D, p i Y) ≤ ∑ i ∈ D, W.prob (p i) := by
  unfold prob
  rw [sum_comm]
  apply sum_le_sum
  intro ω hω
  have hnonneg (i : α) (_ : i ∈ D) :
      0 ≤ if p i (W.sites ω) then W.mass ω else 0 := by
    split
    · exact W.positive _ hω
    · exact le_rfl
  by_cases he : ∃ i ∈ D, p i (W.sites ω)
  · rw [if_pos he]
    obtain ⟨i,hi,hp⟩ := he
    simpa only [if_pos hp] using single_le_sum hnonneg hi
  · rw [if_neg he]
    exact sum_nonneg hnonneg

theorem contains_le (D : Finset (Finset ℤ)) {q : ℝ} (hq : 0 ≤ q)
    {B : ℕ} (hB : D.card ≤ B) (h : ∀ U ∈ D, W.contains U ≤ q) :
    W.prob (fun Y => ∃ U ∈ D, U ⊆ Y) ≤ B * q := by
  calc
    _ ≤ ∑ U ∈ D, W.contains U := W.exists_le D (fun U Y => U ⊆ Y)
    _ ≤ ∑ _ ∈ D, q := sum_le_sum h
    _ = D.card * q := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hq

variable {X H M ℓ r : ℕ} {π θ : ℝ}

/-- Separate success hypotheses allow different behavior on progressions
and on sparse or injective sumsets even under dependent sampling. -/
structure Tests (X H M ℓ r : ℕ) (π θ : ℝ) : Prop where
  progressions : ∀ U ⊆ A, IsProgression ℓ U → W.contains U ≤ π
  supports : ∀ U ⊆ A, M < U.card → ShortSum X H U → W.contains U ≤ θ ^ U.card
  rectangles : ∀ U ⊆ A, FullPair r U → W.contains U ≤ θ ^ U.card


/-- All the sizes available to the strict support test. -/
def sizes (n M : ℕ) : Finset ℕ := (range (n+1)).filter (M < ·)

theorem mem_sizes {n m : ℕ} : m ∈ sizes n M ↔ m ≤ n ∧ M < m := by
  simp [sizes,Nat.lt_succ_iff]

/-- Exact numerical upper bound for the contribution from large supports. -/
def tail (X H n M : ℕ) (θ : ℝ) : ℝ :=
  ∑ m ∈ sizes n M, ((m : ℝ)+1) ^ (5*X*H) * θ ^ m

variable {W}

theorem Tests.ap_bound (h : W.Tests X H M ℓ r π θ) (hl : 2 ≤ ℓ) (hp : 0 ≤ π) :
    W.prob (fun Y => ∃ U ⊆ Y, IsProgression ℓ U) ≤ (A.card : ℝ) ^ 2 * π := by
  have hq := W.contains_le (apFamily A ℓ) hp (apFamily_card A hl) fun U hU => by
    obtain ⟨hA,ht⟩ := mem_apFamily.mp hU
    exact h.progressions U hA ht
  push_cast at hq
  refine le_trans (W.mono ?_) hq
  rintro Y hY ⟨U,hU,ht⟩
  exact ⟨U,mem_apFamily.mpr ⟨hU.trans hY,ht⟩,hU⟩

theorem Tests.pair_bound (h : W.Tests X H M ℓ r π θ) (ht : 0 ≤ θ) :
    W.prob (fun Y => ∃ U ⊆ Y, FullPair r U) ≤
      (A.card : ℝ) ^ (4*r+1) * θ ^ (r^2) := by
  have hq := W.contains_le (pairFamily A r) (pow_nonneg ht (r^2)) (pairFamily_card A r)
    fun U hU => by
      obtain ⟨hA,hp⟩ := mem_pairFamily.mp hU
      simpa only [hp.size] using h.rectangles U hA hp
  push_cast at hq
  refine le_trans (W.mono ?_) hq
  rintro Y hY ⟨U,hU,hp⟩
  exact ⟨U,mem_pairFamily.mpr ⟨hU.trans hY,hp⟩,hU⟩

theorem Tests.support_bound (h : W.Tests X H M ℓ r π θ)
    (hA : A.card ≤ 2 ^ X) (hH : 0 < H) (ht : 0 ≤ θ) :
    W.prob (fun Y => ∃ U ⊆ Y, M < U.card ∧ ShortSum X H U) ≤ tail X H A.card M θ := by
  let p := fun m Y => ∃ U ∈ family A X H m, U ⊆ Y
  refine le_trans (W.mono ?_) ((W.exists_le (sizes A.card M) p).trans ?_)
  · rintro Y hY ⟨U,hU,hm,hs⟩
    have hu := hU.trans hY
    exact ⟨U.card,mem_sizes.mpr ⟨card_le_card hu,hm⟩,U,mem_family.mpr ⟨hu,rfl,hs⟩,hU⟩
  · apply sum_le_sum
    intro m hm
    have hm' := (mem_sizes.mp hm).2
    have hq := W.contains_le (family A X H m) (pow_nonneg ht m)
      (family_card_pow hA hH (Nat.zero_le M |>.trans_lt hm')) fun U hU => by
        obtain ⟨hu,hsize,hs⟩ := mem_family.mp hU
        simpa only [hsize] using h.supports U hu (hsize ▸ hm') hs
    push_cast at hq
    exact hq

/-- Union bound before estimating the middle sum. -/
theorem Tests.failure_bound (h : W.Tests X H M ℓ r π θ)
    (hA : A.card ≤ 2 ^ X) (hH : 0 < H) (hl : 2 ≤ ℓ) (hp : 0 ≤ π) (ht : 0 ≤ θ) :
    W.prob (Failure X H M ℓ r) ≤ (A.card : ℝ)^2 * π + tail X H A.card M θ +
      (A.card : ℝ)^(4*r+1) * θ^(r^2) := by
  let pa := fun Y : Finset ℤ => ∃ U ⊆ Y, IsProgression ℓ U
  let ps := fun Y : Finset ℤ => ∃ U ⊆ Y, M < U.card ∧ ShortSum X H U
  let pr := fun Y : Finset ℤ => ∃ U ⊆ Y, FullPair r U
  rw [add_assoc]
  exact (W.or_le pa (fun Y => ps Y ∨ pr Y)).trans <|
    add_le_add (h.ap_bound hl hp) ((W.or_le ps pr).trans <|
      add_le_add (h.support_bound hA hH ht) (h.pair_bound ht))

end Sample
end
end CarrierCount

#print axioms CarrierCount.Sample.Tests.failure_bound