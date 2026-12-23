import LevelProductProjection

/-!
# Iterating moving-factor projection

A factorization in the induced moving factor lifts to another actual
factorization in the original poset. The persistent choices multiply,
their supports add, and the inner base is included in the new shift.
Active-set containments compose at the two projected ordinary levels.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] {Q : Finset P}

omit [PartialOrder P] in
theorem spread_union [DecidableEq ↥Q] (C E : Finset ↥Q) : spread (C ∪ E) = spread C ∪ spread E :=
  image_union _ _

omit [PartialOrder P] in
theorem spread_gap {A B W : Finset ↥Q} (hw : IsGap A B W) :
    IsGap (spread A) (spread B) (spread W) := by
  intro x
  by_cases hx : x ∈ Q
  · let p : Q := ⟨x,hx⟩
    change p.val ∈ spread W ↔ p.val ∈ spread B ∧ p.val ∉ spread A
    rw [spread_at,spread_at,spread_at]
    exact hw p
  · exact iff_of_false (fun h => hx (spread_subset W h))
      (fun h => hx (spread_subset B h.1))

theorem spread_parallel {H T : Finset ↥Q} (h : Parallel H T) :
    Parallel (spread H) (spread T) := by
  intro x hx y hy
  obtain ⟨hxq,hx'⟩ := mem_spread.mp hx
  obtain ⟨hyq,hy'⟩ := mem_spread.mp hy
  exact h hx' hy'

namespace Factor
variable [Fintype P] {L R H I : Finset P} {L' R' H' Q' C E : Finset ↥Q}

theorem compose (h : Factor L R H Q) (h' : Factor L' R' H' Q') :
    Factor (L ∪ spread L') (fill L H (spread R')) (H ∪ spread H') (spread Q') := by
  have hlow := (mem_interval.mp
    (h.assemble (local_empty H) (spread_local h'.low))).1
  have hhigh := (mem_interval.mp
    (h.assemble (local_full H) (spread_local h'.high))).1
  refine ⟨by simpa [fill] using hlow,hhigh,?_,?_,?_⟩
  · exact union_subset_union Subset.rfl ((spread_le.mpr h'.ordered).trans subset_union_right)
  · intro x
    have hw := spread_gap h'.gap x
    simp only [spread_union,mem_union] at hw
    have ho (hx : x ∈ H) : x ∉ spread L' :=
      fun hm => (h.apart hx (spread_subset L' hm)).1 le_rfl
    have hn : x ∈ H ∨ x ∈ spread R' → x ∉ L := by
      intro hx
      exact ((h.gap x).mp (mem_union.mpr (hx.imp_right (fun h => spread_subset R' h)))).2
    rw [mem_union,mem_union,mem_fill,mem_union]
    tauto
  · intro x hx y hy
    rcases mem_union.mp hx with hx | hx
    · exact h.apart hx (spread_subset Q' hy)
    · exact spread_parallel h'.apart hx hy

omit [Fintype P] [PartialOrder P] in
theorem fill_compose (L H₀ : Finset P) (L' I' K' : Finset ↥Q) :
    fill L H₀ (spread (fill L' I' K')) =
      fill (L ∪ spread L') (H₀ ∪ spread I') (spread K') := by
  ext x
  simp only [fill,spread_union,mem_union]
  tauto

theorem base_shift (h : Factor L R H Q) (L' : Finset ↥Q) (a : P → ℕ) (s : ℤ) :
    rank s a (L ∪ spread L') =
      rank s a L + mass (fun p : Q => a p.val) L' := by
  have hd := h.fixed_free.mono_right ((spread_subset L').trans subset_union_right)
  rw [rank,rank,← spread_mass a L']
  unfold mass
  rw [sum_union hd,Int.natCast_add,add_assoc]

theorem compose_count (h : Factor L R H Q) (H' : Finset ↥Q) :
    J (H ∪ spread H') = J H * J H' := by
  rw [J_union (h.apart.mono Subset.rfl (spread_subset H')),J_spread]

theorem compose_support (h : Factor L R H Q) (H' : Finset ↥Q) (a : P → ℕ) :
    supportZ a (H ∪ spread H') =
      sums (supportZ a H) (supportZ (fun p : Q => a p.val) H') := by
  rw [supportZ_union _ (h.apart.mono Subset.rfl (spread_subset H')),supportZ_spread]

/-- Every active choice in the inner moving order is active in the original one. -/
theorem projection_twice (h : Factor L R H Q) (h' : Factor L' R' H' Q')
    (hi : I ∈ localIdeals H) (hc : C ∈ localIdeals H') (he : E ∈ localIdeals Q') :
    spread (spread (U Q' E.card)) ⊆ U P (fill L I (spread (fill L' C E))).card := by
  have houter := h.moving_sub hi (spread_local (mem_interval.mp (h'.assemble hc he)).1)
  rw [spread_card] at houter
  exact (spread_le.mpr (h'.moving_sub hc he)).trans houter

theorem compose_active (h : Factor L R H Q) (h' : Factor L' R' H' Q')
    (hi : I ∈ localIdeals H) (hc : C ∈ localIdeals H') (he : E ∈ localIdeals Q')
    (ha : H ⊆ U P (fill L I (spread (fill L' C E))).card)
    (ha' : H' ⊆ U Q (fill L' C E).card) :
    H ∪ spread H' ⊆ U P (fill L I (spread (fill L' C E))).card := by
  have houter := h.moving_sub hi (spread_local (mem_interval.mp (h'.assemble hc he)).1)
  rw [spread_card] at houter
  exact union_subset ha ((spread_le.mpr ha').trans houter)

end Factor

#print axioms Factor.compose
#print axioms Factor.fill_compose
#print axioms Factor.base_shift
#print axioms Factor.compose_count
#print axioms Factor.compose_support
#print axioms Factor.projection_twice
#print axioms Factor.compose_active

end LevelProduct
