import ShortFactorCover
import ShortFactorChains

/-!
# The two order conditions for the local projection bound

The first condition bounds the sum of truncated sizes of parallel
chains. The second excludes two parallel chains of length b. Both
conditions hold in every induced subposet. A family of singletons
turns the first condition into a width bound when L is positive.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset WeightedPoset LevelProduct LevelProduct.Chains
open scoped Classical

/-- Local order hypotheses for the projection lemma. -/
structure Bounds (P : Type) [PartialOrder P] (T L b : ℕ) : Prop where
  trunc : ∀ {ι : Type} [Fintype ι] {G : ι → Finset P}, System G →
    (∑ i, min (G i).card L) ≤ T
  pair : ∀ {C D : Finset P}, Chain C → Chain D → Parallel C D → b ≤ C.card → D.card < b

variable {P : Type} [PartialOrder P] {T L b : ℕ}

/-- The two order hypotheses follow from the three tests on sites. -/
theorem available_bounds [Fintype P] {X r : ℕ} {Y : Finset ℤ} {s : ℤ}
    {a : P → ℕ} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (ht : (32/η)^5 ≤ (X : ℝ))
    (hr : 0 < r)
    (hsafe : ¬ CarrierCount.Failure X ⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊
      ⌊(X : ℝ) ^ (26/25 : ℝ)⌋₊ ⌈η * X / 2⌉₊ r Y)
    (ha : ∀ x, 0 < a x) (hy : (ideals P).image (rank s a) ⊆ Y) :
    Bounds P ⌊η * X⌋₊ (⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊ - 1) (r^3) where
  trunc hg := chain_truncation hη hη' ht hsafe hg ha hy
  pair := chain_pair hr hsafe ha hy

/-- Arbitrary index subsets may be used. Empty chains contribute zero. -/
theorem Bounds.on_finset (h : Bounds P T L b) {ι : Type}
    (S : Finset ι) (G : ι → Finset P) (hc : ∀ i ∈ S, Chain (G i))
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Parallel (G i) (G j)) :
    (∑ i ∈ S, min (G i).card L) ≤ T := by
  let J := S.filter fun i => (G i).Nonempty
  have hj : J ⊆ S := filter_subset _ _
  have hg : System (fun i : J => G i) := by
    refine ⟨fun i => (mem_filter.mp i.property).2, fun i => hc i (hj i.property), ?_⟩
    intro i j hn
    exact hp i (hj i.property) j (hj j.property) (fun he => hn (Subtype.ext he))
  have he : (∑ i ∈ J, min (G i).card L) = ∑ i ∈ S, min (G i).card L := by
    apply sum_subset hj
    intro i hi hn
    have hz : G i = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hne => hn (mem_filter.mpr ⟨hi,hne⟩))
    simp [hz]
  rw [← he, ← sum_attach J (fun i => min (G i).card L)]
  exact h.trunc hg

theorem Bounds.width (h : Bounds P T L b) (hL : 0 < L) : AtMost P T := by
  intro A ha
  let G := fun x : P => ({x} : Finset P)
  have hc : ∀ x ∈ A, Chain (G x) := by
    intro x _ y hy z hz
    exact .inl ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm).le
  have hp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Parallel (G x) (G y) := by
    intro x hx y hy hn u hu v hv
    rw [mem_singleton.mp hu, mem_singleton.mp hv]
    exact ⟨fun he => hn (ha x hx y hy he), fun he => hn (ha y hy x hx he).symm⟩
  simpa [G,min_eq_left (show 1 ≤ L from hL)] using h.on_finset A G hc hp

private theorem spread_chain {V : Finset P} {C : Finset ↥V} (hc : Chain C) :
    Chain (spread C) := by
  intro x hx y hy
  obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
  exact hc _ hx' _ hy'

private theorem spread_parallel {V : Finset P} {C D : Finset ↥V} (hp : Parallel C D) :
    Parallel (spread C) (spread D) := by
  intro x hx y hy
  obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
  exact hp hx' hy'

theorem Bounds.induced (h : Bounds P T L b) (V : Finset P) :
    Bounds (↥V) T L b := by
  constructor
  · intro ι inst G hg
    have hs : System (fun i => spread (G i)) :=
      ⟨fun i => (hg.nonempty i).image _, fun i => spread_chain (hg.chain i),
        fun i j hn => spread_parallel (hg.apart i j hn)⟩
    simpa only [spread_card] using h.trunc hs
  · intro C D hc hd hp hC
    have hh := h.pair (spread_chain hc) (spread_chain hd) (spread_parallel hp)
    simpa only [spread_card] using hh ((spread_card C).symm ▸ hC)

#print axioms available_bounds
#print axioms Bounds.on_finset
#print axioms Bounds.width
#print axioms Bounds.induced
end ShortFactor
