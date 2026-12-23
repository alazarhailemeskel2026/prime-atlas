import WeightedLevelBase

/-!
# Intervals of ideals and their ordinary levels

For ideals L ⊆ R and W = R ∖ L, restricting to W and adjoining L
give inverse order isomorphisms between the interval and the ideals
of the induced order on W. These maps translate ordinary sizes and
weighted ranks. For the two endpoints of a level, the projection
identifies that level with a complete level in the active order, on
which every active atom can still be either omitted or included.
-/

set_option autoImplicit false
namespace WeightedLevel
open Finset WeightedPoset

variable {P : Type} [PartialOrder P] [Fintype P] {L R I W : Finset P} {x : P} {t : ℕ}

/-- All ideals of the ambient poset between two endpoints. -/
noncomputable def interval (L R : Finset P) : Finset (Finset P) := by
  classical
  exact (ideals P).filter (fun I => L ⊆ I ∧ I ⊆ R)

theorem mem_interval : I ∈ interval L R ↔ I ∈ ideals P ∧ L ⊆ I ∧ I ⊆ R := by
  classical
  exact mem_filter

theorem interval_nonempty (hL : L ∈ ideals P) (hlr : L ⊆ R) :
    (interval L R).Nonempty :=
  ⟨L, mem_interval.mpr ⟨hL, Subset.rfl, hlr⟩⟩

theorem level_interval : level P t ⊆ interval (A P t) (B P t) := by
  intro I hi
  exact mem_interval.mpr ⟨(mem_level.mp hi).1, A_subset hi, subset_B hi⟩

section Maps
omit [PartialOrder P] [Fintype P]

/-- Work with a specified difference W, so the construction also applies
to active sets without changing their subtype by a cast. -/
def IsGap (L R W : Finset P) : Prop := ∀ x, x ∈ W ↔ x ∈ R ∧ x ∉ L

noncomputable def piece (W I : Finset P) : Finset ↥W := by
  classical
  exact W.attach.filter (fun x => x.val ∈ I)

theorem mem_piece {p : W} : p ∈ piece W I ↔ p.val ∈ I := by
  classical
  simp [piece]

noncomputable def paste (L : Finset P) (C : Finset ↥W) : Finset P := by
  classical
  exact L ∪ C.image Subtype.val

theorem mem_paste {C : Finset ↥W} :
    x ∈ paste L C ↔ x ∈ L ∨ ∃ hx : x ∈ W, (⟨x, hx⟩ : W) ∈ C := by
  classical
  unfold paste
  rw [mem_union]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro h
    obtain ⟨⟨y, hy⟩, hc, hval⟩ := mem_image.mp h
    change y = x at hval
    subst y
    exact ⟨hy, hc⟩
  · rintro ⟨hx, hc⟩
    exact mem_image.mpr ⟨⟨x, hx⟩, hc, rfl⟩

theorem mem_paste_free (hw : IsGap L R W) {C : Finset ↥W} (p : W) :
    p.val ∈ paste L C ↔ p ∈ C := by
  rw [mem_paste, or_iff_right ((hw _).mp p.property).2]
  exact ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨p.property, hc⟩⟩

theorem piece_paste (hw : IsGap L R W) (C : Finset ↥W) :
    piece W (paste L C) = C := by
  ext p
  rw [mem_piece, mem_paste_free hw]

theorem paste_piece (hw : IsGap L R W) (hli : L ⊆ I) (hir : I ⊆ R) :
    paste L (piece W I) = I := by
  ext x
  rw [mem_paste]
  constructor
  · rintro (hx | ⟨_, hx⟩)
    · exact hli hx
    · exact mem_piece.mp hx
  · intro hx
    by_cases hl : x ∈ L
    · exact .inl hl
    · exact .inr ⟨(hw _).mpr ⟨hir hx, hl⟩, mem_piece.mpr hx⟩

theorem paste_subset (hw : IsGap L R W) {C D : Finset ↥W} :
    paste L C ⊆ paste L D ↔ C ⊆ D := by
  constructor
  · intro h p hp
    exact (mem_paste_free hw p).mp (h ((mem_paste_free hw p).mpr hp))
  · intro h x hx
    rcases mem_paste.mp hx with hl | ⟨hw', hp⟩
    · exact mem_paste.mpr (.inl hl)
    · exact mem_paste.mpr (.inr ⟨hw', h hp⟩)

private theorem paste_disjoint (hw : IsGap L R W) (C : Finset ↥W) [DecidableEq P] :
    Disjoint L (C.image Subtype.val) := by
  apply disjoint_left.mpr
  intro x hx hc
  obtain ⟨p, _, rfl⟩ := mem_image.mp hc
  exact ((hw _).mp p.property).2 hx

theorem paste_card (hw : IsGap L R W) (C : Finset ↥W) :
    (paste L C).card = L.card + C.card := by
  classical
  rw [paste, card_union_of_disjoint (paste_disjoint hw C),
    card_image_of_injective _ Subtype.val_injective]

theorem paste_mass (hw : IsGap L R W) (C : Finset ↥W) (a : P → ℕ) :
    mass a (paste L C) = mass a L + mass (fun p : W => a p.val) C := by
  classical
  unfold mass paste
  rw [sum_union (paste_disjoint hw C), sum_image (fun _ _ _ _ h => Subtype.ext h)]

theorem paste_rank (hw : IsGap L R W) (C : Finset ↥W) (a : P → ℕ) (s : ℤ) :
    rank s a (paste L C) = rank (rank s a L) (fun p : W => a p.val) C := by
  simp only [rank, paste_mass hw, Int.natCast_add, add_assoc]

end Maps

omit [Fintype P] in
theorem piece_down (W : Finset P) (hi : Down I) : Down (piece W I) := by
  intro p q hq hpq
  exact mem_piece.mpr (hi (mem_piece.mp hq) hpq)

theorem paste_mem_interval (hL : L ∈ ideals P) (hR : R ∈ ideals P) (hlr : L ⊆ R)
    (hw : IsGap L R W) {C : Finset ↥W} (hc : C ∈ ideals W) :
    paste L C ∈ interval L R := by
  refine mem_interval.mpr ⟨mem_ideals.mpr ?_, fun _ hx => mem_paste.mpr (.inl hx), ?_⟩
  · intro x y hy hxy
    apply mem_paste.mpr
    rcases mem_paste.mp hy with hyL | ⟨hyw, hyC⟩
    · exact .inl (mem_ideals.mp hL hyL hxy)
    by_cases hxl : x ∈ L
    · exact .inl hxl
    have hxw := (hw x).mpr ⟨mem_ideals.mp hR ((hw y).mp hyw).1 hxy, hxl⟩
    exact .inr ⟨hxw, mem_ideals.mp hc hyC hxy⟩
  · intro x hx
    rcases mem_paste.mp hx with hxl | ⟨hxw, _⟩
    · exact hlr hxl
    · exact ((hw x).mp hxw).1

/-- The full order correspondence on a shifted ideal interval. -/
noncomputable def intervalIso (hL : L ∈ ideals P) (hR : R ∈ ideals P) (hlr : L ⊆ R)
    (hw : IsGap L R W) : ↥(ideals W) ≃o ↥(interval L R) where
  toEquiv := {
    toFun := fun C => ⟨paste L C.val, paste_mem_interval hL hR hlr hw C.property⟩
    invFun := fun K => ⟨piece W K.val, mem_ideals.mpr
      (piece_down W (mem_ideals.mp (mem_interval.mp K.property).1))⟩
    left_inv := fun C => Subtype.ext (piece_paste hw C.val)
    right_inv := fun K => Subtype.ext (paste_piece hw (mem_interval.mp K.property).2.1
      (mem_interval.mp K.property).2.2) }
  map_rel_iff' := by
    intro C D
    exact paste_subset hw

theorem interval_card (hL : L ∈ ideals P) (hR : R ∈ ideals P) (hlr : L ⊆ R)
    (hw : IsGap L R W) : (interval L R).card = (ideals W).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (intervalIso hL hR hlr hw).toEquiv).symm

theorem U_gap : IsGap (A P t) (B P t) (U P t) := fun _ => mem_U

theorem active_interval_card (ht : t ≤ Fintype.card P) :
    (interval (A P t) (B P t)).card = (ideals (U P t)).card :=
  interval_card A_ideal B_ideal (A_subset_B ht) U_gap

theorem level_card_le (ht : t ≤ Fintype.card P) :
    (level P t).card ≤ (ideals (U P t)).card :=
  (card_le_card level_interval).trans (active_interval_card ht).le

theorem active_card_le (P : Type) [PartialOrder P] [Fintype P] (t : ℕ) :
    (U P t).card + 1 ≤ (ideals (U P t)).card := by
  obtain ⟨h, h', _⟩ := induced_support (fun _ : P => 1) (fun _ => Nat.zero_lt_one) (U P t)
  exact h.trans h'

theorem piece_level (hi : I ∈ level P t) :
    piece (U P t) I ∈ level (U P t) (t - (A P t).card) := by
  obtain ⟨hd, e⟩ := mem_level.mp hi
  have hc := paste_card U_gap (piece (U P t) I)
  rw [paste_piece U_gap (A_subset hi) (subset_B hi), e] at hc
  exact mem_level.mpr ⟨mem_ideals.mpr (piece_down _ (mem_ideals.mp hd)), by omega⟩

theorem paste_level (ht : t ≤ Fintype.card P) {C : Finset ↥(U P t)}
    (hc : C ∈ level (U P t) (t - (A P t).card)) : paste (A P t) C ∈ level P t := by
  obtain ⟨hd, e⟩ := mem_level.mp hc
  refine mem_level.mpr ⟨(mem_interval.mp
    (paste_mem_interval A_ideal B_ideal (A_subset_B ht) U_gap hd)).1, ?_⟩
  rw [paste_card U_gap, e, Nat.add_sub_of_le (A_card_le ht)]

/-- Every original active decision remains flexible on the projected level. -/
theorem projected_active (p : U P t) :
    p ∈ U (U P t) (t - (A P t).card) := by
  obtain ⟨hb, ha⟩ := mem_U.mp p.property
  obtain ⟨I, hi, hxi⟩ := mem_B.mp hb
  refine mem_U.mpr ⟨mem_B.mpr ⟨_, piece_level hi, mem_piece.mpr hxi⟩, ?_⟩
  intro h
  apply ha
  apply mem_A.mpr
  intro K hk
  exact mem_piece.mp (A_subset (piece_level hk) h)

#print axioms intervalIso
#print axioms interval_card
#print axioms paste_rank
#print axioms active_interval_card
#print axioms level_card_le
#print axioms active_card_le
#print axioms piece_level
#print axioms paste_level
#print axioms projected_active

end WeightedLevel
