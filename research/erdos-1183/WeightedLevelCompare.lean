import WeightedLevelInterval
import Mathlib.Data.Real.Basic

/-!
# Uniform comparison for upward events on intervals of ideals

For two intervals with ordered lower endpoints and ordered upper endpoints,
we compare uniform probabilities of any upward event by an explicit
injection. A component of the symmetric difference can be switched if it
avoids the prescribed lower endpoint on the right and stays inside the
upper endpoint on the left. We describe the union of these components by
a closure property. The resulting pair map is an involution, preserves both
intervals, and places the whole first ideal inside the new second ideal.
-/

set_option autoImplicit false
namespace WeightedLevel
open Finset WeightedPoset

variable {P : Type} [PartialOrder P] [Fintype P] {L R C E I K : Finset P} {x y : P}

section Components
omit [Fintype P]

private def differs (I K : Finset P) (x : P) : Prop := ¬ (x ∈ I ↔ x ∈ K)

/-- A point is movable if it belongs to a set of disagreements which
avoids the boundaries and is closed under comparison with a disagreement. -/
private def movable (R C : Finset P) (d : P → Prop) (x : P) : Prop :=
  ∃ S : P → Prop, S x ∧
    (∀ z, S z → d z ∧ z ∈ R ∧ z ∉ C) ∧
    ∀ p q, S p → d q → (p ≤ q ∨ q ≤ p) → S q

private theorem movable_bounds {d : P → Prop} (h : movable R C d x) :
    x ∈ R ∧ x ∉ C := by
  obtain ⟨_, hx, hb, _⟩ := h
  exact (hb x hx).2

private theorem movable_along {d : P → Prop} (h : movable R C d x)
    (hy : d y) (hxy : x ≤ y ∨ y ≤ x) : movable R C d y := by
  obtain ⟨S, hx, hb, hclosed⟩ := h
  exact ⟨S, hclosed _ _ hx hy hxy, hb, hclosed⟩

private theorem movable_iff {d : P → Prop} (hx : d x) (hy : d y) (hxy : x ≤ y) :
    movable R C d x ↔ movable R C d y :=
  ⟨fun h => movable_along h hy (.inl hxy), fun h => movable_along h hx (.inr hxy)⟩

/-- All disagreements on the first side form one admissible set. -/
private theorem movable_of_left (hi : Down I) (hk : Down K) (hir : I ⊆ R) (hck : C ⊆ K)
    (hx : x ∈ I) (hxk : x ∉ K) : movable R C (differs I K) x := by
  refine ⟨fun z => z ∈ I ∧ z ∉ K, ⟨hx, hxk⟩, ?_, ?_⟩
  · rintro z ⟨hz, hn⟩
    exact ⟨fun he => hn (he.mp hz), hir hz, fun hc => hn (hck hc)⟩
  · rintro p q ⟨hp, hn⟩ hq (hpq | hqp)
    · have hqk : q ∉ K := fun h => hn (hk h hpq)
      exact ⟨Classical.byContradiction fun hqi => hq (iff_of_false hqi hqk), hqk⟩
    · have hqi := hi hp hqp
      exact ⟨hqi, fun hqk => hq (iff_of_true hqi hqk)⟩

end Components

section Switch
omit [PartialOrder P]

private noncomputable def replaceOn (S : P → Prop) (I K : Finset P) : Finset P := by
  classical
  exact univ.filter (fun x => if S x then x ∈ K else x ∈ I)

private theorem take_left {S : P → Prop} (h : ¬ S x) : x ∈ replaceOn S I K ↔ x ∈ I := by
  classical
  simp [replaceOn, h]

private theorem take_right {S : P → Prop} (h : S x) : x ∈ replaceOn S I K ↔ x ∈ K := by
  classical
  simp [replaceOn, h]

private theorem replace_twice (S : P → Prop) (I K : Finset P) :
    replaceOn S (replaceOn S I K) (replaceOn S K I) = I := by
  ext x
  by_cases h : S x
  · rw [take_right h, take_right h]
  · rw [take_left h, take_left h]

private theorem differs_replace (S : P → Prop) (I K : Finset P) :
    differs (replaceOn S I K) (replaceOn S K I) = differs I K := by
  funext x
  apply propext
  unfold differs
  by_cases h : S x
  · rw [take_right h, take_right h]
    exact not_congr iff_comm
  · rw [take_left h, take_left h]

end Switch

/-- A comparison crossing the boundary between switched and unswitched
points must have an endpoint at which the two ideals agree. -/
private theorem replace_down {S : P → Prop} (hi : Down I) (hk : Down K)
    (h : ∀ p q, p ≤ q → differs I K p → differs I K q → (S p ↔ S q)) :
    Down (replaceOn S I K) := by
  intro p q hq hpq
  by_cases hp : S p <;> by_cases hs : S q
  · exact (take_right hp).mpr (hk ((take_right hs).mp hq) hpq)
  · have hqi := (take_left hs).mp hq
    have hpi := hi hqi hpq
    apply (take_right hp).mpr
    by_contra hpk
    have hqk : q ∉ K := fun hz => hpk (hk hz hpq)
    exact hs ((h p q hpq (fun he => hpk (he.mp hpi)) (fun he => hqk (he.mp hqi))).mp hp)
  · have hqk := (take_right hs).mp hq
    have hpk := hk hqk hpq
    apply (take_left hp).mpr
    by_contra hpi
    have hqi : q ∉ I := fun hz => hpi (hi hz hpq)
    exact hp ((h p q hpq (fun he => hpi (he.mpr hpk)) (fun he => hqi (he.mpr hqk))).mpr hs)
  · exact (take_left hp).mpr (hi ((take_left hs).mp hq) hpq)

private noncomputable def exchange (R C : Finset P) (p : Finset P × Finset P) :
    Finset P × Finset P :=
  let S := movable R C (differs p.1 p.2)
  (replaceOn S p.1 p.2, replaceOn S p.2 p.1)

private theorem exchange_twice (R C : Finset P) : Function.Involutive (exchange R C) := by
  rintro ⟨I, K⟩
  dsimp only [exchange]
  rw [differs_replace, replace_twice, replace_twice]

private theorem exchange_mem (hlc : L ⊆ C) (hre : R ⊆ E)
    (hi : I ∈ interval L R) (hk : K ∈ interval C E) :
    (exchange R C (I, K)).1 ∈ interval L R ∧
    (exchange R C (I, K)).2 ∈ interval C E ∧ I ⊆ (exchange R C (I, K)).2 := by
  obtain ⟨hI, hli, hir⟩ := mem_interval.mp hi
  obtain ⟨hK, hck, hke⟩ := mem_interval.mp hk
  have hdi := mem_ideals.mp hI
  have hdk := mem_ideals.mp hK
  let S := movable R C (differs I K)
  have hs : ∀ p q, p ≤ q → differs I K p → differs I K q → (S p ↔ S q) :=
    fun _ _ hpq hp hq => movable_iff hp hq hpq
  have hs' : ∀ p q, p ≤ q → differs K I p → differs K I q → (S p ↔ S q) :=
    fun p q hpq hp hq => hs p q hpq (fun he => hp he.symm) (fun he => hq he.symm)
  refine ⟨mem_interval.mpr ⟨mem_ideals.mpr (replace_down hdi hdk hs), ?_, ?_⟩,
    mem_interval.mpr ⟨mem_ideals.mpr (replace_down hdk hdi hs'), ?_, ?_⟩, ?_⟩
  · intro p hp
    have hn : ¬ S p := fun h => (movable_bounds h).2 (hlc hp)
    exact (take_left hn).mpr (hli hp)
  · intro p hp
    by_cases h : S p
    · exact (movable_bounds h).1
    · exact hir ((take_left h).mp hp)
  · intro p hp
    have hn : ¬ S p := fun h => (movable_bounds h).2 hp
    exact (take_left hn).mpr (hck hp)
  · intro p hp
    by_cases h : S p
    · exact hre (movable_bounds h).1
    · exact hke ((take_left h).mp hp)
  · intro p hp
    by_cases h : S p
    · exact (take_right h).mpr hp
    · exact (take_left h).mpr (Classical.byContradiction fun hn =>
        h (movable_of_left hdi hdk hir hck hp hn))

/-- An event only needs to be upward closed among ideals. -/
def Upward (H : Finset P → Prop) : Prop :=
  ∀ ⦃I K⦄, I ∈ ideals P → K ∈ ideals P → I ⊆ K → H I → H K

/-- Counting form of the comparison. No division or nonemptiness is needed. -/
theorem compare_counts (hlc : L ⊆ C) (hre : R ⊆ E)
    {H : Finset P → Prop} [DecidablePred H] (hh : Upward H) :
    ((interval L R).filter H).card * (interval C E).card ≤
      ((interval C E).filter H).card * (interval L R).card := by
  rw [Nat.mul_comm ((interval C E).filter H).card, ← card_product, ← card_product]
  refine card_le_card_of_injOn (exchange R C) ?_ (exchange_twice R C).injective.injOn
  rintro ⟨I, K⟩ hp
  obtain ⟨hi', hk⟩ := mem_product.mp hp
  obtain ⟨hi, he⟩ := mem_filter.mp hi'
  obtain ⟨hi₂, hk₂, hsub⟩ := exchange_mem hlc hre hi hk
  exact mem_product.mpr ⟨hi₂, mem_filter.mpr ⟨hk₂,
    hh (mem_interval.mp hi).1 (mem_interval.mp hk₂).1 hsub he⟩⟩

open scoped Classical

/-- Probability for the uniform law on a nonempty finite family. -/
noncomputable def prob (F : Finset (Finset P)) (H : Finset P → Prop) : ℝ :=
  ((F.filter H).card : ℝ) / F.card

omit [PartialOrder P] [Fintype P] in
theorem prob_le_one {F : Finset (Finset P)} (hf : F.Nonempty) (H : Finset P → Prop) :
    prob F H ≤ 1 := by
  have hf' : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hf)
  rw [prob, div_le_iff₀ hf', one_mul, Nat.cast_le]
  exact card_filter_le _ _

/-- Uniform probabilities increase on intervals with both endpoints increasing. -/
theorem stochastic_comparison (hL : L ∈ ideals P) (hC : C ∈ ideals P)
    (hlr : L ⊆ R) (hce : C ⊆ E) (hlc : L ⊆ C) (hre : R ⊆ E)
    {H : Finset P → Prop} (hh : Upward H) :
    prob (interval L R) H ≤ prob (interval C E) H := by
  have h₁ : 0 < ((interval L R).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (interval_nonempty hL hlr))
  have h₂ : 0 < ((interval C E).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (interval_nonempty hC hce))
  rw [prob, prob, div_le_div_iff₀ h₁ h₂, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact compare_counts hlc hre hh

theorem level_comparison {l j : ℕ} (hlj : l ≤ j) (hj : j ≤ Fintype.card P)
    {H : Finset P → Prop} (hh : Upward H) :
    prob (interval (A P l) (B P l)) H ≤ prob (interval (A P j) (B P j)) H :=
  stochastic_comparison A_ideal A_ideal (A_subset_B (hlj.trans hj)) (A_subset_B hj)
    (A_mono hlj hj) (B_mono hlj hj) hh

#print axioms compare_counts
#print axioms stochastic_comparison
#print axioms level_comparison

end WeightedLevel
