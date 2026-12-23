import WeightedLevelWidth

/-!
# Ideals of induced orders on subsets of one ambient poset

The family `localIdeals W` represents the ideals of W as subsets of the
ambient type. This lets us compare nested induced orders and combine
independent choices without a change of coordinates. Restriction and
downward extension give monotonicity of the ideal counts. Two
cross-incomparable subsets contribute the product of their ideal counts.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] {W V H Q I K : Finset P}

/-- No comparability is allowed, including equality. -/
def Parallel (H Q : Finset P) : Prop :=
  ∀ ⦃x⦄, x ∈ H → ∀ ⦃y⦄, y ∈ Q → ¬ x ≤ y ∧ ¬ y ≤ x

theorem Parallel.symm (h : Parallel H Q) : Parallel Q H :=
  fun _ hx _ hy => (h hy hx).symm

theorem Parallel.mono (h : Parallel H Q) (h₁ : I ⊆ H) (h₂ : K ⊆ Q) : Parallel I K :=
  fun _ hx _ hy => h (h₁ hx) (h₂ hy)

theorem Parallel.disjoint (h : Parallel H Q) : Disjoint H Q :=
  disjoint_left.mpr (fun _ hx hy => (h hx hy).1 le_rfl)

def On (W I : Finset P) : Prop :=
  I ⊆ W ∧ ∀ ⦃x y : P⦄, x ∈ W → y ∈ I → x ≤ y → x ∈ I

def localIdeals (W : Finset P) : Finset (Finset P) :=
  W.powerset.filter (On W)

theorem mem_local : I ∈ localIdeals W ↔ On W I := by
  rw [localIdeals, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

/-- Number of ideals of the order induced on W. -/
def J (W : Finset P) : ℕ := (ideals W).card

theorem J_lower (W : Finset P) : W.card + 1 ≤ J W := by
  obtain ⟨h₁, h₂, _⟩ := induced_support (fun _ : P => 1) (fun _ => Nat.zero_lt_one) W
  exact h₁.trans h₂

theorem J_pos (W : Finset P) : 0 < J W := (Nat.succ_pos _).trans_le (J_lower W)

theorem J_upper (W : Finset P) : J W ≤ 2 ^ W.card :=
  (induced_support (fun _ : P => 1) (fun _ => Nat.zero_lt_one) W).2.2

/-- Realize a choice on the subtype as an ambient subset. -/
def spread (C : Finset ↥W) : Finset P := C.image Subtype.val

omit [PartialOrder P] in
theorem mem_spread {C : Finset ↥W} {x : P} :
    x ∈ spread C ↔ ∃ hx : x ∈ W, (⟨x,hx⟩ : W) ∈ C := by
  constructor
  · intro h
    obtain ⟨⟨y, hy⟩, hc, hval⟩ := mem_image.mp h
    change y = x at hval
    subst y
    exact ⟨hy,hc⟩
  · rintro ⟨hx,hc⟩
    exact mem_image.mpr ⟨⟨x,hx⟩,hc,rfl⟩

omit [PartialOrder P] in
theorem spread_subset (C : Finset ↥W) : spread C ⊆ W :=
  fun _ hx => (mem_spread.mp hx).choose

omit [PartialOrder P] in
theorem spread_at {C : Finset ↥W} (p : W) : p.val ∈ spread C ↔ p ∈ C :=
  mem_spread.trans ⟨fun ⟨_,hc⟩ => hc, fun hc => ⟨p.property,hc⟩⟩

omit [PartialOrder P] in
theorem piece_spread (C : Finset ↥W) : piece W (spread C) = C := by
  ext p
  rw [mem_piece, spread_at]

omit [PartialOrder P] in
theorem spread_piece (hi : I ⊆ W) : spread (piece W I) = I := by
  ext x
  rw [mem_spread]
  exact ⟨fun ⟨_,h⟩ => mem_piece.mp h, fun h => ⟨hi h, mem_piece.mpr h⟩⟩

omit [PartialOrder P] in
theorem spread_card (C : Finset ↥W) : (spread C).card = C.card :=
  card_image_of_injective _ Subtype.val_injective

omit [PartialOrder P] in
theorem spread_mass (a : P → ℕ) (C : Finset ↥W) :
    mass a (spread C) = mass (fun p : W => a p.val) C := by
  unfold mass spread
  exact sum_image (fun _ _ _ _ h => Subtype.ext h)

omit [PartialOrder P] in
theorem spread_le {C D : Finset ↥W} : spread C ⊆ spread D ↔ C ⊆ D := by
  constructor
  · intro h p hp
    exact (spread_at p).mp (h ((spread_at p).mpr hp))
  · exact image_subset_image

theorem spread_local {C : Finset ↥W} (hc : C ∈ ideals W) : spread C ∈ localIdeals W := by
  apply mem_local.mpr
  refine ⟨spread_subset C, ?_⟩
  intro x y hx hy hxy
  obtain ⟨hyw, hyc⟩ := mem_spread.mp hy
  exact mem_spread.mpr ⟨hx, mem_ideals.mp hc hyc hxy⟩

theorem local_piece (hi : I ∈ localIdeals W) : piece W I ∈ ideals W := by
  apply mem_ideals.mpr
  intro p q hq hpq
  exact mem_piece.mpr ((mem_local.mp hi).2 p.property (mem_piece.mp hq) hpq)

def localIso (W : Finset P) : ↥(ideals W) ≃o ↥(localIdeals W) where
  toEquiv := {
    toFun := fun C => ⟨spread C.val, spread_local C.property⟩
    invFun := fun I => ⟨piece W I.val, local_piece I.property⟩
    left_inv := fun C => Subtype.ext (piece_spread C.val)
    right_inv := fun I => Subtype.ext (spread_piece (mem_local.mp I.property).1) }
  map_rel_iff' := by
    intro C D
    exact spread_le

theorem local_card (W : Finset P) : (localIdeals W).card = J W := by
  simpa only [Fintype.card_coe, J] using (Fintype.card_congr (localIso W).toEquiv).symm

theorem local_restrict (hw : W ⊆ V) (hi : I ∈ localIdeals V) :
    I ∩ W ∈ localIdeals W := by
  refine mem_local.mpr ⟨inter_subset_right, ?_⟩
  intro x y hx hy hxy
  exact mem_inter.mpr ⟨(mem_local.mp hi).2 (hw hx) (mem_inter.mp hy).1 hxy,hx⟩

/-- Downward closure in a larger induced order. -/
def extend (V I : Finset P) : Finset P :=
  V.filter (fun x => ∃ y ∈ I, x ≤ y)

theorem extend_local (V I : Finset P) : extend V I ∈ localIdeals V := by
  refine mem_local.mpr ⟨filter_subset _ _, ?_⟩
  intro x y hx hy hxy
  obtain ⟨z, hz, hyz⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨hx,z,hz,hxy.trans hyz⟩

theorem extend_restrict (hw : W ⊆ V) (hi : I ∈ localIdeals W) :
    extend V I ∩ W = I := by
  ext x
  rw [mem_inter]
  constructor
  · rintro ⟨he,hx⟩
    obtain ⟨y,hy,hxy⟩ := (mem_filter.mp he).2
    exact (mem_local.mp hi).2 hx hy hxy
  · intro h
    have hx := (mem_local.mp hi).1 h
    exact ⟨mem_filter.mpr ⟨hw hx,x,h,le_rfl⟩,hx⟩

theorem extend_le (hw : W ⊆ V) (hi : I ∈ localIdeals W) (hk : K ∈ localIdeals W) :
    extend V I ⊆ extend V K ↔ I ⊆ K := by
  constructor
  · intro h
    have hsub := inter_subset_inter h (Subset.rfl : W ⊆ W)
    rwa [extend_restrict hw hi, extend_restrict hw hk] at hsub
  · intro h x hx
    obtain ⟨hxv,y,hy,hxy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxv,y,h hy,hxy⟩

theorem J_mono (h : W ⊆ V) : J W ≤ J V := by
  rw [← local_card, ← local_card]
  refine card_le_card_of_injOn (extend V) (fun _ _ => extend_local _ _) ?_
  intro I hi K hk he
  exact Subset.antisymm ((extend_le h hi hk).mp (le_of_eq he))
    ((extend_le h hk hi).mp (ge_of_eq he))

theorem local_union (h : Parallel H Q) (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) :
    I ∪ K ∈ localIdeals (H ∪ Q) := by
  obtain ⟨his, hid⟩ := mem_local.mp hi
  obtain ⟨hks, hkd⟩ := mem_local.mp hk
  refine mem_local.mpr ⟨union_subset_union his hks, ?_⟩
  intro x y hx hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact mem_union_left _ (hid hx hy hxy)
  · exact ((h hx (hks hy)).1 hxy).elim
  · exact ((h (his hy) hx).2 hxy).elim
  · exact mem_union_right _ (hkd hx hy hxy)

theorem union_restrict (h : Parallel H Q) (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) :
    (I ∪ K) ∩ H = I := by
  ext x
  rw [mem_inter, mem_union]
  constructor
  · rintro ⟨hi' | hk', hx⟩
    · exact hi'
    · exact ((h hx ((mem_local.mp hk).1 hk')).1 le_rfl).elim
  · exact fun hx => ⟨.inl hx, (mem_local.mp hi).1 hx⟩

/-- The complete product count, with no order-convexity condition on the union. -/
theorem J_union (h : Parallel H Q) : J (H ∪ Q) = J H * J Q := by
  rw [← local_card, ← local_card, ← local_card, ← card_product]
  symm
  refine card_bij' (fun p _ => p.1 ∪ p.2) (fun I _ => (I ∩ H, I ∩ Q)) ?_ ?_ ?_ ?_
  · intro p hp
    exact local_union h (mem_product.mp hp).1 (mem_product.mp hp).2
  · intro I hi
    exact mem_product.mpr ⟨local_restrict subset_union_left hi,
      local_restrict subset_union_right hi⟩
  · rintro ⟨I,K⟩ hp
    obtain ⟨hi,hk⟩ := mem_product.mp hp
    change ((I ∪ K) ∩ H, (I ∪ K) ∩ Q) = (I,K)
    exact Prod.ext (union_restrict h hi hk)
      (by rw [union_comm]; exact union_restrict h.symm hk hi)
  · intro I hi
    have his := (mem_local.mp hi).1
    change I ∩ H ∪ I ∩ Q = I
    rw [← inter_union_distrib_left, inter_eq_left.mpr his]

theorem J_mul_le (h : Parallel H Q) (hh : H ⊆ V) (hq : Q ⊆ V) : J H * J Q ≤ J V := by
  rw [← J_union h]
  exact J_mono (union_subset hh hq)

#print axioms localIso
#print axioms extend_le
#print axioms J_mono
#print axioms J_union
#print axioms J_mul_le

end LevelProduct
