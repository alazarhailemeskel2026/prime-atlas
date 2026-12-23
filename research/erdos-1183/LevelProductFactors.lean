import LevelProductLocal

/-!
# Two independent factors of an ideal interval

A factorization specifies the included and excluded coordinates by
its endpoints L and R, and separates the free set into two mutually
incomparable parts H and Q. Its product isomorphism preserves the two
coordinates exactly. The cardinality, ordinary sizes and shifted ranks
are given by the product and addition formulas.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P] {L R H Q I K S : Finset P} {x : P}

structure Factor (L R H Q : Finset P) : Prop where
  low : L ∈ ideals P
  high : R ∈ ideals P
  ordered : L ⊆ R
  gap : IsGap L R (H ∪ Q)
  apart : Parallel H Q

def fill (L I K : Finset P) : Finset P := L ∪ (I ∪ K)

omit [PartialOrder P] [Fintype P] in
theorem mem_fill : x ∈ fill L I K ↔ x ∈ L ∨ x ∈ I ∨ x ∈ K := by
  rw [fill, mem_union, mem_union]

omit [PartialOrder P] [Fintype P] in
theorem spread_piece_inter (W I : Finset P) : spread (piece W I) = I ∩ W := by
  ext x
  rw [mem_spread, mem_inter]
  exact ⟨fun ⟨hx, h⟩ => ⟨mem_piece.mp h,hx⟩, fun ⟨h,hx⟩ => ⟨hx,mem_piece.mpr h⟩⟩

namespace Factor
variable (h : Factor L R H Q)
include h

theorem flip : Factor L R Q H :=
  ⟨h.low,h.high,h.ordered,by rw [union_comm]; exact h.gap,h.apart.symm⟩

theorem fixed_free : Disjoint L (H ∪ Q) :=
  disjoint_left.mpr (fun _ hx hy => ((h.gap _).mp hy).2 hx)

theorem assemble (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) :
    fill L I K ∈ interval L R := by
  obtain ⟨hsub,hd⟩ := mem_local.mp (local_union h.apart hi hk)
  have hr : fill L I K ⊆ R := by
    intro y hy
    rcases mem_union.mp hy with hl | hu
    · exact h.ordered hl
    · exact ((h.gap y).mp (hsub hu)).1
  refine mem_interval.mpr ⟨mem_ideals.mpr ?_,subset_union_left,hr⟩
  intro x y hy hxy
  by_cases hx : x ∈ L
  · exact mem_union_left _ hx
  have hw := (h.gap x).mpr ⟨mem_ideals.mp h.high (hr hy) hxy, hx⟩
  rcases mem_union.mp hy with hl | hu
  · exact mem_union_left _ (mem_ideals.mp h.low hl hxy)
  · exact mem_union_right _ (hd hw hu hxy)

theorem left_at (hx : x ∈ H) (hk : K ∈ localIdeals Q) :
    x ∈ fill L I K ↔ x ∈ I := by
  have hxL := ((h.gap x).mp (mem_union_left _ hx)).2
  have hxK : x ∉ K := fun hK => (h.apart hx ((mem_local.mp hk).1 hK)).1 le_rfl
  rw [mem_fill, or_iff_right hxL, or_iff_left hxK]

theorem right_at (hx : x ∈ Q) (hi : I ∈ localIdeals H) :
    x ∈ fill L I K ↔ x ∈ K := by
  rw [fill, union_comm I K]
  exact h.flip.left_at hx hi

theorem recover (hs : S ∈ interval L R) : fill L (S ∩ H) (S ∩ Q) = S := by
  obtain ⟨_,hls,hsr⟩ := mem_interval.mp hs
  ext y
  rw [mem_fill, mem_inter, mem_inter]
  constructor
  · rintro (hl | ⟨hy,_⟩ | ⟨hy,_⟩)
    · exact hls hl
    · exact hy
    · exact hy
  · intro hy
    by_cases hl : y ∈ L
    · exact .inl hl
    rcases mem_union.mp ((h.gap y).mpr ⟨hsr hy,hl⟩) with hh | hq
    · exact .inr (.inl ⟨hy,hh⟩)
    · exact .inr (.inr ⟨hy,hq⟩)

theorem iff_fill : S ∈ interval L R ↔
    ∃ I ∈ localIdeals H, ∃ K ∈ localIdeals Q, fill L I K = S := by
  constructor
  · intro hs
    have hd := mem_ideals.mp (mem_interval.mp hs).1
    have localPart (W : Finset P) : S ∩ W ∈ localIdeals W := by
      refine mem_local.mpr ⟨inter_subset_right, ?_⟩
      intro x y hx hy hxy
      exact mem_inter.mpr ⟨hd (mem_inter.mp hy).1 hxy,hx⟩
    exact ⟨_, localPart H, _, localPart Q, h.recover hs⟩
  · rintro ⟨I,hi,K,hk,rfl⟩
    exact h.assemble hi hk

theorem fill_le {I' K' : Finset P} (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q)
    (hi' : I' ∈ localIdeals H) (hk' : K' ∈ localIdeals Q) :
    fill L I K ⊆ fill L I' K' ↔ I ⊆ I' ∧ K ⊆ K' := by
  constructor
  · intro hle
    constructor
    · intro y hy
      have hh := (mem_local.mp hi).1 hy
      exact (h.left_at hh hk').mp (hle ((h.left_at hh hk).mpr hy))
    · intro y hy
      have hq := (mem_local.mp hk).1 hy
      exact (h.right_at hq hi').mp (hle ((h.right_at hq hi).mpr hy))
  · rintro ⟨h₁,h₂⟩
    exact union_subset_union Subset.rfl (union_subset_union h₁ h₂)

theorem fill_card (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) :
    (fill L I K).card = L.card + I.card + K.card := by
  have h₁ := (mem_local.mp hi).1
  have h₂ := (mem_local.mp hk).1
  rw [fill, card_union_of_disjoint (h.fixed_free.mono_right (union_subset_union h₁ h₂)),
    card_union_of_disjoint (h.apart.disjoint.mono h₁ h₂), add_assoc]

theorem fill_mass (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) (a : P → ℕ) :
    mass a (fill L I K) = mass a L + mass a I + mass a K := by
  have h₁ := (mem_local.mp hi).1
  have h₂ := (mem_local.mp hk).1
  unfold mass fill
  rw [sum_union (h.fixed_free.mono_right (union_subset_union h₁ h₂)),
    sum_union (h.apart.disjoint.mono h₁ h₂), add_assoc]

theorem fill_rank (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) (a : P → ℕ) (s : ℤ) :
    rank s a (fill L I K) = rank s a L + mass a I + mass a K := by
  simp only [rank,h.fill_mass hi hk,Int.natCast_add,add_assoc]

theorem count : (interval L R).card = J H * J Q := by
  rw [interval_card h.low h.high h.ordered h.gap, ← J_union h.apart]
  rfl

theorem take_first {C : Finset ↥H} {T : Finset ↥Q} (ht : T ∈ ideals Q) :
    piece H (fill L (spread C) (spread T)) = C := by
  ext p
  rw [mem_piece,h.left_at p.property (spread_local ht),spread_at]

theorem take_second {C : Finset ↥H} {T : Finset ↥Q} (hc : C ∈ ideals H) :
    piece Q (fill L (spread C) (spread T)) = T := by
  ext p
  rw [mem_piece,h.right_at p.property (spread_local hc),spread_at]

/-- The coordinates are the actual ideals of the two induced orders. -/
def productIso : (↥(ideals H) × ↥(ideals Q)) ≃o ↥(interval L R) where
  toEquiv := {
    toFun := fun p => ⟨fill L (spread p.1.val) (spread p.2.val),
      h.assemble (spread_local p.1.property) (spread_local p.2.property)⟩
    invFun := fun S =>
      let hd := mem_ideals.mp (mem_interval.mp S.property).1
      (⟨piece H S.val,mem_ideals.mpr (piece_down H hd)⟩,
       ⟨piece Q S.val,mem_ideals.mpr (piece_down Q hd)⟩)
    left_inv := fun p => Prod.ext (Subtype.ext (h.take_first p.2.property))
      (Subtype.ext (h.take_second p.1.property))
    right_inv := fun S => Subtype.ext (by
      change fill L (spread (piece H S.val)) (spread (piece Q S.val)) = S.val
      rw [spread_piece_inter, spread_piece_inter, h.recover S.property]) }
  map_rel_iff' := by
    intro p q
    exact (h.fill_le (spread_local p.1.property) (spread_local p.2.property)
      (spread_local q.1.property) (spread_local q.2.property)).trans
      (and_congr spread_le spread_le)

end Factor

#print axioms Factor.productIso
#print axioms Factor.iff_fill
#print axioms Factor.count
#print axioms Factor.fill_card
#print axioms Factor.fill_rank

end LevelProduct
