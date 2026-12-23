import ShortFactorConditions

/-!
# Movable cuts on a chain cover

For two ideals in one ordinary level, each of the two differences
contains at most w(b−1) points. On each covering chain a single pair
of extremal ideals witnesses every movable cut at this level. This
bounds the active set U by w²(b−1) and bounds each coordinate's range
by 1+w(b−1).
-/

set_option autoImplicit false
namespace ShortFactor
open Finset WeightedPoset WeightedLevel LevelProduct LevelProduct.Chains
open scoped Classical

variable {P : Type} [PartialOrder P] {w T L b t : ℕ}

/-- The two differences between ideals are cross-incomparable. -/
theorem differences {I J : Finset P} (hi : Down I) (hj : Down J) :
    Parallel (I \ J) (J \ I) := by
  intro x hx y hy
  obtain ⟨hxi,hxj⟩ := mem_sdiff.mp hx
  obtain ⟨hyj,hyi⟩ := mem_sdiff.mp hy
  exact ⟨fun h => hxj (hj hyj h), fun h => hyi (hi hxi h)⟩

theorem comparable {C I J : Finset P} (hc : Chain C) (hi : Down I) (hj : Down J) :
    C ∩ I ⊆ C ∩ J ∨ C ∩ J ⊆ C ∩ I := by
  by_cases h : C ∩ I ⊆ C ∩ J
  · exact .inl h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h
  obtain ⟨hxc,hxi⟩ := mem_inter.mp hx
  right
  intro y hy
  obtain ⟨hyc,hyj⟩ := mem_inter.mp hy
  rcases hc x hxc y hyc with hxy | hyx
  · exact False.elim (hx' (mem_inter.mpr ⟨hxc,hj hyj hxy⟩))
  exact mem_inter.mpr ⟨hyc,hi hxi hyx⟩

theorem cover_card (g : Cover P w) (A : Finset P) {n : ℕ}
    (h : ∀ i, (g.C i ∩ A).card ≤ n) : A.card ≤ w*n := by
  have hs : A ⊆ univ.biUnion (fun i => g.C i ∩ A) := by
    intro x hx
    obtain ⟨i,hi⟩ := g.covers x
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hi,hx⟩⟩
  have hc := (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ (fun i _ => h i))
  simpa using hc

variable [Fintype P] {I J : Finset P}

/-- The number of points exchanged by two ideals in the same level. -/
theorem exchange_card (g : Cover P w) (h : Bounds P T L b)
    (hi : I ∈ level P t) (hj : J ∈ level P t) : (I \ J).card ≤ w * (b-1) := by
  have hp := differences (mem_ideals.mp (mem_level.mp hi).1) (mem_ideals.mp (mem_level.mp hj).1)
  have hchain (i) (A : Finset P) : Chain (g.C i ∩ A) :=
    fun x hx y hy => g.chain i x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  by_cases hsmall : ∀ i, (g.C i ∩ (I \ J)).card ≤ b-1
  · exact cover_card g _ hsmall
  obtain ⟨i,hlarge⟩ := not_forall.mp hsmall
  rw [card_sdiff_comm ((mem_level.mp hi).2.trans (mem_level.mp hj).2.symm)]
  apply cover_card g
  intro j
  have hh := h.pair (hchain i (I \ J)) (hchain j (J \ I))
    (hp.mono inter_subset_right inter_subset_right) (by omega)
  omega

private theorem cut_mono {C : Finset P} (hc : Chain C)
    (hi : I ∈ level P t) (hj : J ∈ level P t)
    (hle : (C ∩ I).card ≤ (C ∩ J).card) : C ∩ I ⊆ C ∩ J := by
  rcases comparable hc (mem_ideals.mp (mem_level.mp hi).1)
    (mem_ideals.mp (mem_level.mp hj).1) with h | h
  · exact h
  exact (eq_of_subset_of_card_le h hle).symm.le

/-- One chain meets the active set in at most w(b−1) points. -/
theorem active_chain (g : Cover P w) (h : Bounds P T L b) (t : ℕ)
    {C : Finset P} (hc : Chain C) : (C ∩ U P t).card ≤ w * (b-1) := by
  rcases (level P t).eq_empty_or_nonempty with he | hn
  · have hz : C ∩ U P t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨K,hK,_⟩ := mem_B.mp (mem_U.mp (mem_inter.mp hx).2).1
      exact notMem_empty _ (he ▸ hK)
    simp [hz]
  obtain ⟨I,hi,hmax⟩ := (level P t).exists_max_image (fun K => (C ∩ K).card) hn
  obtain ⟨J,hj,hmin⟩ := (level P t).exists_min_image (fun K => (C ∩ K).card) hn
  apply le_trans _ (exchange_card g h hi hj)
  apply card_le_card
  intro x hx
  obtain ⟨hxc,hxu⟩ := mem_inter.mp hx
  obtain ⟨hxb,hxa⟩ := mem_U.mp hxu
  obtain ⟨K,hk,hxk⟩ := mem_B.mp hxb
  have hxi := cut_mono hc hk hi (hmax _ hk) (mem_inter.mpr ⟨hxc,hxk⟩)
  refine mem_sdiff.mpr ⟨(mem_inter.mp hxi).2,?_⟩
  intro hxj
  apply hxa
  apply mem_A.mpr
  intro N hn
  exact (mem_inter.mp (cut_mono hc hj hn (hmin _ hn) (mem_inter.mpr ⟨hxc,hxj⟩))).2

/-- The active-set estimate of the projection lemma. -/
theorem active_card (g : Cover P w) (h : Bounds P T L b) (t : ℕ) :
    (U P t).card ≤ w^2 * (b-1) := by
  rw [sq,mul_assoc]
  exact cover_card g _ (fun i => active_chain g h t (g.chain i))

omit [PartialOrder P] [Fintype P] in
/-- Distinct cuts within a nested family have distinct cardinalities. -/
theorem nested_card {S : Finset (Finset P)} {D : Finset P}
    (hc : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A)
    (hd : ∀ A ∈ S, ∀ B ∈ S, A \ B ⊆ D) : S.card ≤ D.card + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨A,ha,hmin⟩ := S.exists_min_image card hn
  have h : S.card ≤ (range (D.card + 1)).card := by
    apply card_le_card_of_injOn (fun B : Finset P => B.card - A.card)
    · intro B hb
      have h₁ := card_le_card_sdiff_add_card (s := B) (t := A)
      have h₂ := card_le_card (hd B hb A ha)
      apply mem_range.mpr
      change B.card - A.card < D.card + 1
      omega
    · intro B hb C hc' he
      change B.card - A.card = C.card - A.card at he
      have h₁ := hmin B hb
      have h₂ := hmin C hc'
      rcases hc B hb C hc' with h | h
      · exact eq_of_subset_of_card_le h (by omega)
      · exact (eq_of_subset_of_card_le h (by omega)).symm
  rwa [card_range] at h

/-- A coordinate in the level records takes at most 1+w(b−1) values. -/
theorem cut_card (g : Cover P w) (h : Bounds P T L b) (t : ℕ)
    {C : Finset P} (hc : Chain C) :
    ((level P t).image (fun I => C ∩ I)).card ≤ 1 + w*(b-1) := by
  rw [add_comm]
  apply le_trans _ (Nat.add_le_add_right (active_chain g h t hc) 1)
  apply nested_card
  · intro A ha B hb
    obtain ⟨I,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hb
    exact comparable hc (mem_ideals.mp (mem_level.mp hi).1)
      (mem_ideals.mp (mem_level.mp hj).1)
  · intro A ha B hb
    obtain ⟨I,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hb
    intro x hx
    obtain ⟨hxi,hxj⟩ := mem_sdiff.mp hx
    obtain ⟨hxc,hxi⟩ := mem_inter.mp hxi
    exact mem_inter.mpr ⟨hxc,mem_U.mpr ⟨mem_B.mpr ⟨I,hi,hxi⟩,fun hh =>
      hxj (mem_inter.mpr ⟨hxc,mem_A.mp hh J hj⟩)⟩⟩

#print axioms exchange_card
#print axioms active_card
#print axioms cut_card
end ShortFactor
