import WeightedLevelSwitches
import WeightedLevelInterval

/-!
# Level hulls and their centers

For ordinary levels l through j, V is the set of atoms that can vary
somewhere across these levels. F consists of those varying at every
individual level. We identify the smallest enclosing ideal interval and
bound both its number of free atoms and its weighted span by data from
the two endpoint levels. The rank estimate holds for any two choices
of endpoint ideals. On a maximal chain with positive weights the chosen
centers form a strictly increasing sequence.
-/

set_option autoImplicit false
namespace WeightedLevel
open Finset WeightedPoset

variable (P : Type) [PartialOrder P] [Fintype P]

noncomputable def V (l j : ℕ) : Finset P := by
  classical
  exact B P j \ A P l

noncomputable def F (l j : ℕ) : Finset P := by
  classical
  exact B P l \ A P j

noncomputable def band (l j : ℕ) : Finset (Finset P) :=
  (ideals P).filter (fun I => l ≤ I.card ∧ I.card ≤ j)

noncomputable def hull (l j : ℕ) := interval (A P l) (B P j)

variable {P} {l i t j k : ℕ} {I K L R : Finset P} {x : P}

theorem mem_V : x ∈ V P l j ↔ x ∈ B P j ∧ x ∉ A P l := by
  classical
  exact mem_sdiff

theorem mem_F : x ∈ F P l j ↔ x ∈ B P l ∧ x ∉ A P j := by
  classical
  exact mem_sdiff

theorem mem_band : I ∈ band P l j ↔ I ∈ ideals P ∧ l ≤ I.card ∧ I.card ≤ j := mem_filter

theorem mem_hull : I ∈ hull P l j ↔ I ∈ ideals P ∧ A P l ⊆ I ∧ I ⊆ B P j :=
  mem_interval

theorem V_gap : IsGap (A P l) (B P j) (V P l j) := fun _ => mem_V

theorem A_subset_B_of_le (hl : l ≤ j) (hj : j ≤ Fintype.card P) : A P l ⊆ B P j :=
  (A_mono hl hj).trans (A_subset_B hj)

theorem hull_card (hl : l ≤ j) (hj : j ≤ Fintype.card P) :
    (hull P l j).card = (ideals (V P l j)).card :=
  interval_card A_ideal B_ideal (A_subset_B_of_le hl hj) V_gap

theorem level_band (hl : l ≤ t) (hj : t ≤ j) : level P t ⊆ band P l j := by
  intro I hi
  obtain ⟨hd, e⟩ := mem_level.mp hi
  exact mem_band.mpr ⟨hd, hl.trans e.ge, e.le.trans hj⟩

theorem band_hull (hj : j ≤ Fintype.card P) : band P l j ⊆ hull P l j := by
  intro I hi
  obtain ⟨hd, h₁, h₂⟩ := mem_band.mp hi
  have h : I ∈ level P I.card := mem_level.mpr ⟨hd, rfl⟩
  exact mem_hull.mpr ⟨hd, (A_mono h₁ I.card_le_univ).trans (A_subset h),
    (subset_B h).trans (B_mono h₂ hj)⟩

/-- Every interval containing these levels contains their hull. -/
theorem hull_minimal (hl : l ≤ j) (h : band P l j ⊆ interval L R) :
    hull P l j ⊆ interval L R := by
  have hL : L ⊆ A P l := by
    intro y hy
    exact mem_A.mpr (fun _ hi => (mem_interval.mp
      (h (level_band le_rfl hl hi))).2.1 hy)
  have hR : B P j ⊆ R := by
    intro y hy
    obtain ⟨K, hk, hyk⟩ := mem_B.mp hy
    exact (mem_interval.mp (h (level_band hl le_rfl hk))).2.2 hyk
  intro I hi
  obtain ⟨hd, h₁, h₂⟩ := mem_hull.mp hi
  exact mem_interval.mpr ⟨hd, hL.trans h₁, h₂.trans hR⟩

theorem varies_iff (hl : l ≤ j) (hj : j ≤ Fintype.card P) :
    x ∈ V P l j ↔ (∃ I ∈ band P l j, x ∈ I) ∧ (∃ K ∈ band P l j, x ∉ K) := by
  constructor
  · intro h
    obtain ⟨hb, ha⟩ := mem_V.mp h
    obtain ⟨I, hi, hxi⟩ := mem_B.mp hb
    have hmiss : ∃ K ∈ level P l, x ∉ K := by
      by_contra hn
      exact ha (mem_A.mpr (fun K hk => Classical.byContradiction
        (fun hxk => hn ⟨K, hk, hxk⟩)))
    obtain ⟨K, hk, hxk⟩ := hmiss
    exact ⟨⟨I, level_band hl le_rfl hi, hxi⟩, ⟨K, level_band le_rfl hl hk, hxk⟩⟩
  · rintro ⟨⟨I, hi, hxi⟩, ⟨K, hk, hxk⟩⟩
    exact mem_V.mpr ⟨(mem_hull.mp (band_hull hj hi)).2.2 hxi,
      fun h => hxk ((mem_hull.mp (band_hull hj hk)).2.1 h)⟩

theorem persistent_iff (hl : l ≤ j) (hj : j ≤ Fintype.card P) :
    x ∈ F P l j ↔ ∀ t, l ≤ t → t ≤ j → x ∈ U P t := by
  constructor
  · intro h t hlt htj
    obtain ⟨hb, ha⟩ := mem_F.mp h
    exact mem_U.mpr ⟨B_mono hlt (htj.trans hj) hb, fun h => ha (A_mono htj hj h)⟩
  · intro h
    exact mem_F.mpr ⟨(mem_U.mp (h l le_rfl hl)).1, (mem_U.mp (h j hl le_rfl)).2⟩

theorem V_shrink (hli : l ≤ i) (hik : i ≤ k) (hkj : k ≤ j) (hj : j ≤ Fintype.card P) :
    V P i k ⊆ V P l j := by
  intro y hy
  obtain ⟨hb, ha⟩ := mem_V.mp hy
  exact mem_V.mpr ⟨B_mono hkj hj hb, fun h => ha (A_mono hli (hik.trans (hkj.trans hj)) h)⟩

theorem F_shrink (hli : l ≤ i) (hik : i ≤ k) (hkj : k ≤ j) (hj : j ≤ Fintype.card P) :
    F P l j ⊆ F P i k := by
  intro y hy
  obtain ⟨hb, ha⟩ := mem_F.mp hy
  exact mem_F.mpr ⟨B_mono hli (hik.trans (hkj.trans hj)) hb, fun h => ha (A_mono hkj hj h)⟩

theorem V_switch (hj : j ≤ Fintype.card P) :
    x ∈ V P l j ↔ first x ≤ j ∧ l ≤ last x := by
  rw [mem_V, B_switch hj, A_switch, not_lt]

theorem F_switch (hl : l ≤ Fintype.card P) :
    x ∈ F P l j ↔ first x ≤ l ∧ j ≤ last x := by
  rw [mem_F, B_switch hl, A_switch, not_lt]

/-- The moving part is exactly the set with a switch in (l,j]. -/
theorem moving_switch (hl : l ≤ j) (hj : j ≤ Fintype.card P) :
    (x ∈ V P l j ∧ x ∉ F P l j) ↔
      (l < first x ∧ first x ≤ j) ∨ (l < last x + 1 ∧ last x + 1 ≤ j) := by
  have := switch_order x
  rw [V_switch hj, F_switch (hl.trans hj)]
  omega

/-- Two disjoint pieces with a moving atom use the two switches in order.
The atom is active from the end of the earlier piece through the last
level strictly before its second switch. -/
theorem moving_twice (hl : l ≤ j) (hji : j < i) (hi : i ≤ k) (hk : k ≤ Fintype.card P)
    (h₁ : x ∈ V P l j ∧ x ∉ F P l j) (h₂ : x ∈ V P i k ∧ x ∉ F P i k) :
    l < first x ∧ first x ≤ j ∧ i < last x + 1 ∧ last x + 1 ≤ k ∧
    ∀ t, j ≤ t → t ≤ last x → x ∈ U P t := by
  have hleft := (moving_switch hl (hji.le.trans (hi.trans hk))).mp h₁
  have hright := (moving_switch hi hk).mp h₂
  have horder := switch_order x
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro t hj ht
  rw [U_switch (by omega)]
  omega

/-- On pairwise disjoint pieces the selected switch levels are distinct. -/
theorem moving_card_le_two (S : Finset (ℕ × ℕ))
    (hb : ∀ z ∈ S, z.1 ≤ z.2 ∧ z.2 ≤ Fintype.card P)
    (hd : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → z.2 < w.1 ∨ w.2 < z.1)
    (hm : ∀ z ∈ S, x ∈ V P z.1 z.2 ∧ x ∉ F P z.1 z.2) : S.card ≤ 2 := by
  let f := fun z : ℕ × ℕ => if z.1 < first x ∧ first x ≤ z.2 then first x else last x + 1
  have inside (z : ℕ × ℕ) (hz : z ∈ S) : z.1 < f z ∧ f z ≤ z.2 := by
    have h := (moving_switch (hb z hz).1 (hb z hz).2).mp (hm z hz)
    unfold f
    split
    · assumption
    · exact h.resolve_left (by assumption)
  have bound : S.card ≤ ({first x, last x + 1} : Finset ℕ).card := by
    apply card_le_card_of_injOn f
    · intro z _
      change f z ∈ ({first x, last x + 1} : Finset ℕ)
      unfold f
      split <;> simp
    · intro z hz w hw he
      have h₁ := inside z hz
      have h₂ := inside w hw
      by_contra hne
      rcases hd z hz w hw hne with h | h <;> omega
  exact bound.trans (by simpa using card_insert_le (first x) ({last x + 1} : Finset ℕ))

theorem card_V (hl : l ≤ j) (hj : j ≤ Fintype.card P) :
    (V P l j).card ≤ j - l + (U P l).card + (U P j).card := by
  classical
  have hbot := card_B (hl.trans hj)
  have htop := card_B hj
  have h₁ := card_le_B (hl.trans hj)
  have h₂ := A_card_le hj
  rw [V, card_sdiff_of_subset (A_subset_B_of_le hl hj)]
  omega

section Ranks
variable (a : P → ℕ) (s : ℤ)

omit [PartialOrder P] [Fintype P] in
theorem rank_gap {W : Finset P} (hw : IsGap L R W) (hlr : L ⊆ R) :
    rank s a R = rank s a L + mass a W := by
  classical
  have he : W = R \ L := by
    ext y
    rw [hw y, mem_sdiff]
  rw [he]
  have hm := sum_sdiff hlr (f := a)
  unfold rank mass
  omega

/-- Both the lower and upper endpoint ranks are attained by ideals. -/
theorem active_rank (hi : I ∈ level P t) :
    rank s a (A P t) ≤ rank s a I ∧ rank s a I ≤ rank s a (B P t) ∧
    rank s a (B P t) = rank s a (A P t) + mass a (U P t) := by
  have h₁ := A_subset hi
  have h₂ := subset_B hi
  refine ⟨?_, ?_, rank_gap a s U_gap (h₁.trans h₂)⟩
  · have := mass_mono a h₁
    unfold rank
    omega
  · have := mass_mono a h₂
    unfold rank
    omega

/-- The size in integer ranks of the hull is bounded using just two endpoints. -/
theorem hull_rank (hl : l ≤ j) (hi : I ∈ level P l) (hk : K ∈ level P j) :
    1 + (mass a (V P l j) : ℤ) = 1 + rank s a (B P j) - rank s a (A P l) ∧
    1 + (mass a (V P l j) : ℤ) ≤
      1 + rank s a K - rank s a I + mass a (U P l) + mass a (U P j) := by
  have hj := (mem_level.mp hk).2.ge.trans K.card_le_univ
  have he := rank_gap a s V_gap (A_subset_B_of_le hl hj)
  obtain ⟨_, hi', he₁⟩ := active_rank a s hi
  obtain ⟨hk', _, he₂⟩ := active_rank a s hk
  omega

variable {C : Finset (Finset P)} (hc : MaxChain C)

/-- The member at a specified ordinary level of a maximal chain. -/
noncomputable def chainIdeal (hc : MaxChain C) (t : Fin (Fintype.card P + 1)) : Finset P :=
  (hc.level t.val (Nat.lt_succ_iff.mp t.isLt)).choose

theorem chainIdeal_spec (t : Fin (Fintype.card P + 1)) :
    chainIdeal hc t ∈ C ∧ chainIdeal hc t ∈ level P t.val := by
  obtain ⟨h, e⟩ := (hc.level t.val (Nat.lt_succ_iff.mp t.isLt)).choose_spec
  exact ⟨h, mem_level.mpr ⟨hc.1.1 h, e⟩⟩

theorem centers_strict (ha : ∀ x, 0 < a x) :
    StrictMono (fun t => rank s a (chainIdeal hc t)) := by
  intro i j hij
  obtain ⟨hi, hi'⟩ := chainIdeal_spec hc i
  obtain ⟨hj, hj'⟩ := chainIdeal_spec hc j
  apply hc.increasing a ha s hi hj
  rw [(mem_level.mp hi').2, (mem_level.mp hj').2]
  exact hij

theorem centers_hull (i j : Fin (Fintype.card P + 1)) (h : i ≤ j) :
    1 + (mass a (V P i.val j.val) : ℤ) ≤
      1 + rank s a (chainIdeal hc j) - rank s a (chainIdeal hc i) +
        mass a (U P i.val) + mass a (U P j.val) :=
  (hull_rank a s (show i.val ≤ j.val from h)
    (chainIdeal_spec hc i).2 (chainIdeal_spec hc j).2).2

end Ranks

#print axioms hull_minimal
#print axioms varies_iff
#print axioms persistent_iff
#print axioms moving_switch
#print axioms moving_twice
#print axioms moving_card_le_two
#print axioms card_V
#print axioms active_rank
#print axioms hull_rank
#print axioms centers_strict
#print axioms centers_hull

end WeightedLevel
