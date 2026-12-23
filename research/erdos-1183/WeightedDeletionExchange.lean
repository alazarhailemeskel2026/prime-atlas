import WeightedDeletionBase
import WeightedLevelBase

/-!
# Exchange at one level of the ideal lattice

To bound the union and intersection of all ideals of size t, fix an ideal
I of that size. Each other ideal can move closer to I by exchanging just
one atom. For each coordinate outside I that occurs at this level choose
a closest ideal containing it. Every move towards I must remove that
coordinate, so these chosen ideals are distinct. The opposite choices
bound the intersection by the same argument.
-/

set_option autoImplicit false

namespace WeightedDeletion
open Finset WeightedPoset WeightedLevel

variable {P : Type}

/-- An abstract counting form of the closest-ideal injection. A move
    strictly reduces distance and destroys at most one witness. -/
theorem count_changes (L : Finset (Finset P)) {I : Finset P} (hi : I ∈ L)
    (d : Finset P → ℕ) (X : Finset P) (f : P → Finset P → Prop)
    (hx : ∀ x ∈ X, ¬ f x I ∧ ∃ J ∈ L, f x J)
    (step : ∀ J ∈ L, J ≠ I → ∃ K ∈ L, d K < d J ∧
      ∃ p, ∀ x, f x J → ¬ f x K → x = p) :
    X.card + 1 ≤ L.card := by
  classical
  have sel : ∀ x : X, ∃ J : ↥(L.erase I), f x.val J.val ∧
      ∀ K ∈ L, f x.val K → d J.val ≤ d K := by
    intro x
    obtain ⟨hn, K, hk, hfk⟩ := hx x.val x.property
    obtain ⟨J, hj, hmin⟩ := (L.filter (f x.val)).exists_min_image d
      ⟨K, mem_filter.mpr ⟨hk, hfk⟩⟩
    obtain ⟨hjl, hfj⟩ := mem_filter.mp hj
    have hne : J ≠ I := fun he => hn (he ▸ hfj)
    exact ⟨⟨J, mem_erase.mpr ⟨hne, hjl⟩⟩, hfj, fun K h h' => hmin K (mem_filter.mpr ⟨h, h'⟩)⟩
  choose g hg using sel
  have hinj : Function.Injective g := by
    intro x y e
    obtain ⟨hne, hj⟩ := mem_erase.mp (g x).property
    obtain ⟨K, hk, hlt, p, hp⟩ := step (g x).val hj hne
    have hy := hg y
    rw [← e] at hy
    have hxp := hp _ (hg x).1 (fun h => hlt.not_ge ((hg x).2 _ hk h))
    have hyp := hp _ hy.1 (fun h => hlt.not_ge (hy.2 _ hk h))
    exact Subtype.ext (hxp.trans hyp.symm)
  have hle := card_le_card_of_injective hinj
  have he := card_erase_add_one hi
  omega

variable [PartialOrder P] [Fintype P] {t : ℕ} {I J : Finset P}

/-- The level is an antichain. -/
theorem level_le_width (P : Type) [PartialOrder P] [Fintype P] (t : ℕ) :
    (level P t).card ≤ width (ideals P) :=
  le_width (fun _ hi => (mem_level.mp hi).1)
    (card_anti (t := t) (fun _ hi => (mem_level.mp hi).2))

/-- Exchange a maximal atom outside the destination for a minimal missing
    atom of the destination. Both changes preserve downward closure together. -/
theorem exchange [DecidableEq P] (hi : I ∈ level P t) (hj : J ∈ level P t) (hne : J ≠ I) :
    ∃ K ∈ level P t, (K \ I).card < (J \ I).card ∧
      (∃ p, ∀ x, x ∈ J → x ∉ K → x = p) ∧
      (∃ q, ∀ x, x ∉ J → x ∈ K → x = q) := by
  obtain ⟨hid, hci⟩ := mem_level.mp hi
  obtain ⟨hjd, hcj⟩ := mem_level.mp hj
  have hjni : ¬ J ⊆ I := fun h => hne (eq_of_subset_of_card_le h (by omega))
  have hinj : ¬ I ⊆ J := fun h => hne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨p, hp, hmax⟩ := (J \ I).exists_maximal (sdiff_nonempty.mpr hjni)
  obtain ⟨q, hq, hmin⟩ := (I \ J).exists_minimal (sdiff_nonempty.mpr hinj)
  obtain ⟨hpj, hpi⟩ := mem_sdiff.mp hp
  obtain ⟨hqi, hqj⟩ := mem_sdiff.mp hq
  let K := insert q (J.erase p)
  have hd : K ∈ ideals P := by
    apply mem_ideals.mpr
    intro x y hy hxy
    rcases mem_insert.mp hy with hyq | hy'
    · subst y
      have hxi := mem_ideals.mp hid hqi hxy
      by_cases hxj : x ∈ J
      · have hxp : x ≠ p := fun h => hpi (h ▸ hxi)
        exact mem_insert_of_mem (mem_erase.mpr ⟨hxp, hxj⟩)
      · have hqx := hmin (mem_sdiff.mpr ⟨hxi, hxj⟩) hxy
        exact mem_insert.mpr (.inl (le_antisymm hxy hqx))
    · obtain ⟨hyp, hyj⟩ := mem_erase.mp hy'
      have hxj := mem_ideals.mp hjd hyj hxy
      have hxp : x ≠ p := by
        intro e
        have hpy : p ≤ y := e ▸ hxy
        have hyi : y ∉ I := fun h => hpi (mem_ideals.mp hid h hpy)
        exact hyp (le_antisymm (hmax (mem_sdiff.mpr ⟨hyj, hyi⟩) hpy) hpy)
      exact mem_insert_of_mem (mem_erase.mpr ⟨hxp, hxj⟩)
  have hcard : K.card = t := by
    have hq' : q ∉ J.erase p := fun h => hqj (erase_subset _ _ h)
    have hpos := card_pos.mpr (show J.Nonempty from ⟨p, hpj⟩)
    rw [show K = insert q (J.erase p) from rfl, card_insert_of_notMem hq', card_erase_of_mem hpj]
    omega
  have hgap : (K \ I).card < (J \ I).card := by
    have hle : K \ I ⊆ (J \ I).erase p := by
      intro x hx
      obtain ⟨hxk, hxi⟩ := mem_sdiff.mp hx
      have hx' := (mem_insert.mp hxk).resolve_left (fun h => hxi (h.symm ▸ hqi))
      obtain ⟨hxp, hxj⟩ := mem_erase.mp hx'
      exact mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxj, hxi⟩⟩
    exact lt_of_le_of_lt (card_le_card hle) (card_lt_card (erase_ssubset hp))
  refine ⟨K, mem_level.mpr ⟨hd, hcard⟩, hgap, ⟨p, ?_⟩, ⟨q, ?_⟩⟩
  · intro x hx hn
    by_contra h
    exact hn (mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩))
  · intro x hn hx
    exact (mem_insert.mp hx).resolve_right (fun h => hn (erase_subset _ _ h))

/-- Upper and lower endpoints with the actual number of ideals at this level.
    The inequalities are written without subtraction to include level zero. -/
theorem level_bounds (ht : t ≤ Fintype.card P) :
    (B P t).card + 1 ≤ t + (level P t).card ∧
    t + 1 ≤ (A P t).card + (level P t).card := by
  classical
  obtain ⟨I, hi⟩ := level_nonempty ht
  let d := fun J : Finset P => (J \ I).card
  have hct := (mem_level.mp hi).2
  constructor
  · have hcount : (B P t \ I).card + 1 ≤ (level P t).card := by
      apply count_changes (level P t) hi d _ (fun x J => x ∈ J)
      · intro x hx
        obtain ⟨hxb, hxi⟩ := mem_sdiff.mp hx
        exact ⟨hxi, mem_B.mp hxb⟩
      · intro J hj hne
        obtain ⟨K, hk, hlt, hdel, _⟩ := exchange hi hj hne
        exact ⟨K, hk, hlt, hdel⟩
    have hcard := card_sdiff_add_card_eq_card (subset_B hi)
    omega
  · have hcount : (I \ A P t).card + 1 ≤ (level P t).card := by
      apply count_changes (level P t) hi d _ (fun x J => x ∉ J)
      · intro x hx
        obtain ⟨hxi, hxa⟩ := mem_sdiff.mp hx
        refine ⟨fun h => h hxi, ?_⟩
        by_contra! h
        exact hxa (mem_A.mpr h)
      · intro J hj hne
        obtain ⟨K, hk, hlt, _, q, hadd⟩ := exchange hi hj hne
        exact ⟨K, hk, hlt, q, fun x h h' => hadd x h (not_not.mp h')⟩
    have hcard := card_sdiff_add_card_eq_card (A_subset hi)
    omega

theorem active_bound (ht : t ≤ Fintype.card P) :
    (U P t).card + 2 ≤ 2 * (level P t).card := by
  obtain ⟨hl, hu⟩ := level_bounds ht
  have he := card_B ht
  omega

#print axioms exchange
#print axioms level_bounds
#print axioms active_bound

end WeightedDeletion
