import WeightedPoset

/-!
# Ordinary levels, active atoms and switches of a finite poset

The level of an ideal counts atoms, independently of any weights.
The common intersection A and union B are ideals. Their difference U
consists exactly of the atoms that can either be included or omitted
at the given level. The two endpoints of this range are obtained from
a principal ideal and the complement of a principal upper set.
No nonemptiness assumption on the poset is needed.
-/

set_option autoImplicit false
namespace WeightedLevel
open Finset WeightedPoset

variable (P : Type) [PartialOrder P] [Fintype P]

noncomputable def level (t : ℕ) : Finset (Finset P) :=
  (ideals P).filter (fun I => I.card = t)

noncomputable def A (t : ℕ) : Finset P := by
  classical
  exact univ.filter (fun x => ∀ I ∈ level P t, x ∈ I)

noncomputable def B (t : ℕ) : Finset P := by
  classical
  exact univ.filter (fun x => ∃ I ∈ level P t, x ∈ I)

noncomputable def U (t : ℕ) : Finset P := by
  classical
  exact B P t \ A P t

variable {P} {I K : Finset P} {t l j : ℕ} {x y : P}

theorem mem_level : I ∈ level P t ↔ I ∈ ideals P ∧ I.card = t := mem_filter

theorem mem_A : x ∈ A P t ↔ ∀ I ∈ level P t, x ∈ I := by
  classical
  simp only [A, mem_filter, mem_univ, true_and]

theorem mem_B : x ∈ B P t ↔ ∃ I ∈ level P t, x ∈ I := by
  classical
  simp only [B, mem_filter, mem_univ, true_and]

theorem mem_U : x ∈ U P t ↔ x ∈ B P t ∧ x ∉ A P t := by
  classical
  exact mem_sdiff

theorem U_eq [DecidableEq P] : U P t = B P t \ A P t := by
  ext x
  rw [mem_U, mem_sdiff]

theorem A_ideal : A P t ∈ ideals P := by
  apply mem_ideals.mpr
  intro x y hy hxy
  apply mem_A.mpr
  intro I hi
  exact mem_ideals.mp (mem_level.mp hi).1 (mem_A.mp hy I hi) hxy

theorem B_ideal : B P t ∈ ideals P := by
  apply mem_ideals.mpr
  intro x y hy hxy
  obtain ⟨I, hi, hyi⟩ := mem_B.mp hy
  exact mem_B.mpr ⟨I, hi, mem_ideals.mp (mem_level.mp hi).1 hyi hxy⟩

theorem A_subset (hi : I ∈ level P t) : A P t ⊆ I := fun _ hx => mem_A.mp hx I hi

theorem subset_B (hi : I ∈ level P t) : I ⊆ B P t :=
  fun _ hx => mem_B.mpr ⟨I, hi, hx⟩

theorem level_nonempty (ht : t ≤ Fintype.card P) : (level P t).Nonempty := by
  obtain ⟨C, hc⟩ := maximal_exists P
  obtain ⟨I, hi, e⟩ := hc.level t ht
  exact ⟨I, mem_level.mpr ⟨hc.1.1 hi, e⟩⟩

theorem A_subset_B (ht : t ≤ Fintype.card P) : A P t ⊆ B P t := by
  obtain ⟨I, hi⟩ := level_nonempty ht
  exact (A_subset hi).trans (subset_B hi)

theorem A_card_le (ht : t ≤ Fintype.card P) : (A P t).card ≤ t := by
  obtain ⟨I, hi⟩ := level_nonempty ht
  exact (card_le_card (A_subset hi)).trans (mem_level.mp hi).2.le

theorem card_le_B (ht : t ≤ Fintype.card P) : t ≤ (B P t).card := by
  obtain ⟨I, hi⟩ := level_nonempty ht
  exact (mem_level.mp hi).2.ge.trans (card_le_card (subset_B hi))

theorem card_B (ht : t ≤ Fintype.card P) :
    (B P t).card = (A P t).card + (U P t).card := by
  classical
  rw [U_eq, Nat.add_comm, card_sdiff_add_card_eq_card (A_subset_B ht)]

/-- Any chosen ideal occurs on a maximal chain. -/
theorem chain_through (hi : I ∈ ideals P) : ∃ C, MaxChain C ∧ I ∈ C := by
  classical
  let L := (ideals P).powerset.filter (fun C => Nested C ∧ I ∈ C)
  have h : {I} ∈ L := by simp [L, Nested, hi]
  obtain ⟨C, hc, hmax⟩ := L.exists_maximal ⟨_, h⟩
  obtain ⟨hn, hic⟩ := (mem_filter.mp hc).2
  refine ⟨C, ⟨hn, ?_⟩, hic⟩
  intro D hd hcd
  exact hmax (mem_filter.mpr ⟨mem_powerset.mpr hd.1, hd, hcd hic⟩) hcd

theorem level_above (hi : I ∈ ideals P) (hi' : I.card ≤ t) (ht : t ≤ Fintype.card P) :
    ∃ K ∈ level P t, I ⊆ K := by
  obtain ⟨C, hc, hic⟩ := chain_through hi
  obtain ⟨K, hk, e⟩ := hc.level t ht
  exact ⟨K, mem_level.mpr ⟨hc.1.1 hk, e⟩, hc.ordered hic hk (hi'.trans e.ge)⟩

theorem level_below (hi : I ∈ ideals P) (ht : t ≤ I.card) :
    ∃ K ∈ level P t, K ⊆ I := by
  obtain ⟨C, hc, hic⟩ := chain_through hi
  obtain ⟨K, hk, e⟩ := hc.level t (ht.trans I.card_le_univ)
  exact ⟨K, mem_level.mpr ⟨hc.1.1 hk, e⟩, hc.ordered hk hic (e.le.trans ht)⟩

theorem A_mono (h : l ≤ j) (_hj : j ≤ Fintype.card P) : A P l ⊆ A P j := by
  intro x hx
  apply mem_A.mpr
  intro K hk
  obtain ⟨hk', e⟩ := mem_level.mp hk
  obtain ⟨I, hi, hIK⟩ := level_below hk' (h.trans e.ge)
  exact hIK (A_subset hi hx)

theorem B_mono (h : l ≤ j) (hj : j ≤ Fintype.card P) : B P l ⊆ B P j := by
  intro x hx
  obtain ⟨I, hi, hxi⟩ := mem_B.mp hx
  obtain ⟨hi', e⟩ := mem_level.mp hi
  obtain ⟨K, hk, hIK⟩ := level_above hi' (e.le.trans h) hj
  exact subset_B hk (hIK hxi)

#print axioms chain_through
#print axioms level_nonempty
#print axioms card_B
#print axioms A_mono
#print axioms B_mono

end WeightedLevel
