import WeightedLevelBase

/-!
# Exact switching levels

The first possible level for x is the size of its principal ideal.
The last level at which it can be omitted is the size of the complement
of its principal upper set. We prove both descriptions, the ordering of
the two switches and the strict inequalities along comparable atoms.
-/

set_option autoImplicit false
namespace WeightedLevel
open Finset WeightedPoset

variable {P : Type} [PartialOrder P] [Fintype P] {t l j : ℕ} {x y : P}

noncomputable def lowerSet (x : P) : Finset P := by
  classical
  exact univ.filter (fun y => y ≤ x)

noncomputable def upperSet (x : P) : Finset P := by
  classical
  exact univ.filter (fun y => x ≤ y)

noncomputable def omitSet (x : P) : Finset P := by
  classical
  exact univ.filter (fun y => ¬ x ≤ y)

/-- First level at which x can occur. -/
noncomputable def first (x : P) : ℕ := (lowerSet x).card

/-- Last level at which x can be omitted. -/
noncomputable def last (x : P) : ℕ := (omitSet x).card

theorem mem_lowerSet : y ∈ lowerSet x ↔ y ≤ x := by
  classical
  simp [lowerSet]

theorem mem_upperSet : y ∈ upperSet x ↔ x ≤ y := by
  classical
  simp [upperSet]

theorem mem_omitSet : y ∈ omitSet x ↔ ¬ x ≤ y := by
  classical
  simp [omitSet]

theorem last_eq (x : P) : last x = Fintype.card P - (upperSet x).card := by
  classical
  have he : omitSet x = univ \ upperSet x := by
    ext y
    simp only [mem_omitSet, mem_sdiff, mem_univ, mem_upperSet, true_and]
  rw [last, he, card_sdiff_of_subset (subset_univ _), card_univ]

theorem lowerSet_ideal (x : P) : lowerSet x ∈ ideals P := by
  apply mem_ideals.mpr
  intro p q hq hpq
  exact mem_lowerSet.mpr (hpq.trans (mem_lowerSet.mp hq))

theorem omitSet_ideal (x : P) : omitSet x ∈ ideals P := by
  apply mem_ideals.mpr
  intro p q hq hpq
  exact mem_omitSet.mpr (fun h => mem_omitSet.mp hq (h.trans hpq))

/-- The union test at a genuine level. -/
theorem B_switch (ht : t ≤ Fintype.card P) : x ∈ B P t ↔ first x ≤ t := by
  constructor
  · intro h
    obtain ⟨I, hi, hx⟩ := mem_B.mp h
    obtain ⟨hd, e⟩ := mem_level.mp hi
    have hl : lowerSet x ⊆ I := fun _ hp => mem_ideals.mp hd hx (mem_lowerSet.mp hp)
    exact (card_le_card hl).trans e.le
  · intro h
    obtain ⟨I, hi, hs⟩ := level_above (lowerSet_ideal x) h ht
    exact mem_B.mpr ⟨I, hi, hs (mem_lowerSet.mpr le_rfl)⟩

/-- The intersection test also holds vacuously above the last level. -/
theorem A_switch : x ∈ A P t ↔ last x < t := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨I, hi, hs⟩ := level_below (omitSet_ideal x) (le_of_not_gt hn)
    exact mem_omitSet.mp (hs (A_subset hi h)) le_rfl
  · intro h
    apply mem_A.mpr
    intro I hi
    obtain ⟨hd, e⟩ := mem_level.mp hi
    by_contra hx
    have hs : I ⊆ omitSet x :=
      fun _ hp => mem_omitSet.mpr (fun hxp => hx (mem_ideals.mp hd hp hxp))
    exact h.not_ge (e.ge.trans (card_le_card hs))

theorem U_switch (ht : t ≤ Fintype.card P) :
    x ∈ U P t ↔ first x ≤ t ∧ t ≤ last x := by
  rw [mem_U, B_switch ht, A_switch, not_lt]

theorem switch_order (x : P) : first x ≤ last x + 1 := by
  classical
  have hs : lowerSet x ⊆ insert x (omitSet x) := by
    intro y hy
    by_cases h : x ≤ y
    · exact mem_insert.mpr (.inl (le_antisymm (mem_lowerSet.mp hy) h))
    · exact mem_insert.mpr (.inr (mem_omitSet.mpr h))
  exact (card_le_card hs).trans (card_insert_le _ _)

theorem first_strict (h : x < y) : first x < first y := by
  apply card_lt_card
  refine ⟨fun _ hp => mem_lowerSet.mpr ((mem_lowerSet.mp hp).trans h.le), ?_⟩
  intro hn
  exact h.not_ge (mem_lowerSet.mp (hn (mem_lowerSet.mpr le_rfl)))

theorem last_strict (h : x < y) : last x < last y := by
  apply card_lt_card
  refine ⟨fun _ hp => mem_omitSet.mpr (fun he => mem_omitSet.mp hp (h.le.trans he)), ?_⟩
  intro hn
  exact mem_omitSet.mp (hn (mem_omitSet.mpr h.not_ge)) le_rfl

/-- Splitting an interval at both switches makes all three statuses constant. -/
theorem constant_status (hl : l ≤ t) (ht : t ≤ j) (hj : j ≤ Fintype.card P)
    (h₁ : ¬ (l < first x ∧ first x ≤ j))
    (h₂ : ¬ (l < last x + 1 ∧ last x + 1 ≤ j)) :
    (x ∈ A P l ↔ x ∈ A P t) ∧ (x ∈ B P l ↔ x ∈ B P t) ∧
      (x ∈ U P l ↔ x ∈ U P t) := by
  rw [A_switch, A_switch, B_switch (hl.trans (ht.trans hj)), B_switch (ht.trans hj),
    U_switch (hl.trans (ht.trans hj)), U_switch (ht.trans hj)]
  omega

#print axioms B_switch
#print axioms A_switch
#print axioms U_switch
#print axioms switch_order
#print axioms first_strict
#print axioms last_strict
#print axioms constant_status

end WeightedLevel
