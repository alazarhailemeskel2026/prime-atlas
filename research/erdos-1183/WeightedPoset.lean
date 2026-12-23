import ErdosTransfer
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Preorder.Finite

/-!
# Shifted weighted representations of finite Boolean sublattices

We use the Boolean families and the binary closure predicate of
`Erdos1183.Closed` directly. The atom order is inclusion of *absence*
patterns. This makes the required implication order the ordinary subtype
order, and identifies coordinates with exactly the same memberships.

For a nonempty closed family, `represent` identifies that very family with
the image of all ideals of its atom poset. Conversely, `realize` places a
weighted poset with ranks in [u,u+m] on `Fin m`, translating ranks by -u.
The block maps preserve both binary operations and reflect inclusion on
all subsets, including incomparable pairs. Size and rank multiplicities
are preserved. Empty posets and singleton families are allowed.

The remaining results of the first subsection of "Weighted ideals and
intervals of levels" include the atom bound, the characterization of
maximal chains as prefixes of linear extensions, and the support bounds
for every induced finite poset. These results handle the structural
representation step of the linear bound argument.
-/

set_option autoImplicit false

namespace WeightedPoset
open Finset
open Erdos1183 (Closed)

variable {P α : Type}

/-- The empty down-set is included. -/
def Down [PartialOrder P] (I : Finset P) : Prop :=
  ∀ ⦃x y : P⦄, y ∈ I → x ≤ y → x ∈ I

/-- The lattice of ideals, as an enumerated family. -/
noncomputable def ideals (P : Type) [PartialOrder P] [Fintype P] : Finset (Finset P) := by
  classical
  exact univ.filter Down

section Ideals
variable [PartialOrder P] [Fintype P]

@[simp] theorem mem_ideals {I : Finset P} : I ∈ ideals P ↔ Down I := by
  classical
  simp [ideals]

theorem empty_ideal : (∅ : Finset P) ∈ ideals P := by
  simp [Down]

theorem full_ideal : (univ : Finset P) ∈ ideals P := by
  simp [Down]

theorem ideals_closed [DecidableEq P] : Closed (ideals P) := by
  intro I hI K hK
  rw [mem_ideals] at hI hK
  constructor
  · apply mem_ideals.mpr
    intro x y hy hxy
    exact mem_union.mpr ((mem_union.mp hy).imp (fun h => hI h hxy) (fun h => hK h hxy))
  · apply mem_ideals.mpr
    intro x y hy hxy
    exact mem_inter.mpr ⟨hI (mem_inter.mp hy).1 hxy, hK (mem_inter.mp hy).2 hxy⟩

end Ideals

/-- Unshifted weight and integer rank. -/
def mass (a : P → ℕ) (I : Finset P) : ℕ := ∑ p ∈ I, a p

def rank (s : ℤ) (a : P → ℕ) (I : Finset P) : ℤ := s + mass a I

/-- A fixed common set and disjoint, nonempty coordinate groups. -/
structure Blocks (P α : Type) where
  base : Finset α
  part : P → Finset α
  occupied : ∀ p, (part p).Nonempty
  outside : ∀ p, Disjoint base (part p)
  apart : ∀ ⦃p q⦄, p ≠ q → Disjoint (part p) (part q)

namespace Blocks
variable (B : Blocks P α)

def weight (p : P) : ℕ := (B.part p).card

theorem positive (p : P) : 0 < B.weight p := card_pos.mpr (B.occupied p)

variable [DecidableEq α]

def put (I : Finset P) : Finset α := B.base ∪ I.biUnion B.part

theorem mem_put {x : α} {I : Finset P} :
    x ∈ B.put I ↔ x ∈ B.base ∨ ∃ p ∈ I, x ∈ B.part p := by
  rw [put, mem_union, mem_biUnion]

theorem member {x : α} {p : P} (hx : x ∈ B.part p) (I : Finset P) :
    x ∈ B.put I ↔ p ∈ I := by
  constructor
  · intro h
    rcases B.mem_put.mp h with hb | ⟨q, hq, hxq⟩
    · exact (disjoint_left.mp (B.outside p) hb hx).elim
    · have e : p = q := by
        by_contra hn
        exact disjoint_left.mp (B.apart hn) hx hxq
      exact e.symm ▸ hq
  · exact fun hp => B.mem_put.mpr (.inr ⟨p, hp, hx⟩)

theorem put_subset {I K : Finset P} : B.put I ⊆ B.put K ↔ I ⊆ K := by
  constructor
  · intro h p hp
    obtain ⟨x, hx⟩ := B.occupied p
    exact (B.member hx K).mp (h ((B.member hx I).mpr hp))
  · intro h
    exact union_subset_union Subset.rfl (biUnion_subset_biUnion_of_subset_left B.part h)

theorem injective : Function.Injective B.put := by
  intro I K e
  exact Subset.antisymm (B.put_subset.mp (le_of_eq e)) (B.put_subset.mp (ge_of_eq e))

theorem put_union [DecidableEq P] (I K : Finset P) :
    B.put (I ∪ K) = B.put I ∪ B.put K := by
  ext x
  simp only [mem_union, mem_put]
  constructor
  · rintro (hb | ⟨p, hp, hx⟩)
    · exact .inl (.inl hb)
    · rcases hp with hi | hk
      · exact .inl (.inr ⟨p, hi, hx⟩)
      · exact .inr (.inr ⟨p, hk, hx⟩)
  · rintro ((hb | ⟨p, hp, hx⟩) | (hb | ⟨p, hp, hx⟩))
    · exact .inl hb
    · exact .inr ⟨p, .inl hp, hx⟩
    · exact .inl hb
    · exact .inr ⟨p, .inr hp, hx⟩

theorem put_inter [DecidableEq P] (I K : Finset P) :
    B.put (I ∩ K) = B.put I ∩ B.put K := by
  apply Subset.antisymm
  · exact subset_inter (B.put_subset.mpr inter_subset_left)
      (B.put_subset.mpr inter_subset_right)
  · intro x hx
    obtain ⟨hi, hk⟩ := mem_inter.mp hx
    rcases B.mem_put.mp hi with hb | ⟨p, hp, hxp⟩
    · exact B.mem_put.mpr (.inl hb)
    · exact (B.member hxp _).mpr (mem_inter.mpr ⟨hp, (B.member hxp K).mp hk⟩)

theorem put_card (I : Finset P) : (B.put I).card = B.base.card + mass B.weight I := by
  have hb : Disjoint B.base (I.biUnion B.part) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (B.outside p) hx hp
  have hd : (I : Set P).PairwiseDisjoint B.part := fun _ _ _ _ hn => B.apart hn
  rw [put, card_union_of_disjoint hb, card_biUnion hd]
  rfl

variable [PartialOrder P] [Fintype P]

/-- The full image of the ideals, with both operations inherited. -/
noncomputable def family : Finset (Finset α) := (ideals P).image B.put

theorem family_closed : Closed B.family := by
  classical
  intro S hS T hT
  obtain ⟨I, hi, rfl⟩ := mem_image.mp hS
  obtain ⟨K, hk, rfl⟩ := mem_image.mp hT
  obtain ⟨hu, hd⟩ := ideals_closed _ hi _ hk
  rw [← B.put_union, ← B.put_inter]
  exact ⟨mem_image_of_mem B.put hu, mem_image_of_mem B.put hd⟩

theorem family_card : B.family.card = (ideals P).card :=
  card_image_of_injective _ B.injective

theorem family_nonempty : B.family.Nonempty :=
  ⟨_, mem_image_of_mem B.put empty_ideal⟩

/-- Order isomorphism onto any family presented by the blocks. -/
noncomputable def iso {F : Finset (Finset α)} (hf : F = B.family) :
    ↥(ideals P) ≃o ↥F where
  toEquiv := Equiv.ofBijective
    (fun I => ⟨B.put I.val, by rw [hf]; exact mem_image_of_mem B.put I.property⟩) (by
      constructor
      · intro I K he
        exact Subtype.ext (B.injective (congrArg Subtype.val he))
      · intro S
        have hs : S.val ∈ B.family := hf ▸ S.property
        obtain ⟨I, hi, he⟩ := mem_image.mp hs
        exact ⟨⟨I, hi⟩, Subtype.ext he⟩)
  map_rel_iff' := by
    intro I K
    exact B.put_subset

theorem iso_rank {F : Finset (Finset α)} (hf : F = B.family) (I : ↥(ideals P)) :
    ((B.iso hf) I).val.card = B.base.card + mass B.weight I.val := B.put_card I.val

/-- Exact multiplicity for every translated rank, even when ranks repeat. -/
theorem rank_count (s u : ℤ) (a : P → ℕ)
    (he : ∀ I, (B.put I).card + u = rank s a I) (z : ℤ) :
    (B.family.filter fun S => S.card + u = z).card =
      ((ideals P).filter fun I => rank s a I = z).card := by
  rw [family, filter_image, card_image_of_injective _ B.injective]
  simp only [he]

end Blocks

section Patterns

variable [DecidableEq α] (F : Finset (Finset α))

/-- Taking complements inside the family makes the atom order inclusion. -/
def absent (x : α) : Finset (Finset α) := F.filter (fun A => x ∉ A)

variable [Fintype α]

def common : Finset α := univ.filter (fun x => ∀ A ∈ F, x ∈ A)

theorem mem_common (x : α) : x ∈ common F ↔ ∀ A ∈ F, x ∈ A := by
  simp [common]

def varying : Finset α :=
  univ.filter (fun x => x ∉ common F ∧ ∃ A ∈ F, x ∈ A)

/-- The distinct nonconstant absence patterns, ordered by inclusion. -/
abbrev Atom := ↥((varying F).image (absent F))

theorem atom_witness (p : Atom F) : ∃ x ∈ varying F, absent F x = p.val :=
  mem_image.mp p.property

def coordinates : Blocks (Atom F) α where
  base := common F
  part p := (varying F).filter (fun x => absent F x = p.val)
  occupied p := by
    obtain ⟨x, hx, he⟩ := atom_witness F p
    exact ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
  outside p := by
    apply disjoint_left.mpr
    intro x hb hx
    exact (mem_filter.mp (mem_filter.mp hx).1).2.1 hb
  apart := by
    intro p q hn
    apply disjoint_left.mpr
    intro x hp hq
    exact hn (Subtype.ext ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))

/-- In the atom order, a row containing a coordinate of q must contain
    each coordinate of p precisely when p is below q. -/
theorem atom_le_iff (p q : Atom F) {x y : α} (hx : x ∈ (coordinates F).part p)
    (hy : y ∈ (coordinates F).part q) :
    p ≤ q ↔ ∀ A ∈ F, y ∈ A → x ∈ A := by
  change p.val ⊆ q.val ↔ _
  rw [← (mem_filter.mp hx).2, ← (mem_filter.mp hy).2]
  constructor
  · intro h A ha hya
    by_contra hxa
    exact (mem_filter.mp (h (mem_filter.mpr ⟨ha, hxa⟩))).2 hya
  · intro h A ha
    obtain ⟨haf, hxa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haf, fun hya => hxa (h A haf hya)⟩

/-- A coordinate in a block occurs in precisely the rows not listed by
    the corresponding absence pattern. -/
def pick (A : Finset α) : Finset (Atom F) := univ.filter (fun p => A ∉ p.val)

theorem mem_pick {A : Finset α} {p : Atom F} :
    p ∈ pick F A ↔ A ∉ p.val := by
  simp [pick]

theorem pick_member {A : Finset α} (hA : A ∈ F) {p : Atom F}
    {x : α} (hx : absent F x = p.val) : p ∈ pick F A ↔ x ∈ A := by
  rw [mem_pick, ← hx]
  simp [absent, hA]

theorem pick_ideal (A : Finset α) : pick F A ∈ ideals (Atom F) := by
  apply mem_ideals.mpr
  intro p q hq hpq
  exact (mem_pick F).mpr (fun h => (mem_pick F).mp hq (hpq h))

theorem put_pick {A : Finset α} (hA : A ∈ F) : (coordinates F).put (pick F A) = A := by
  ext x
  rw [Blocks.mem_put]
  constructor
  · rintro (hb | ⟨p, hp, hx⟩)
    · exact (mem_common F x).mp hb A hA
    · exact (pick_member F hA (mem_filter.mp hx).2).mp hp
  · intro hx
    by_cases hb : x ∈ common F
    · exact .inl hb
    · have hv : x ∈ varying F := mem_filter.mpr ⟨mem_univ _, hb, A, hA, hx⟩
      let p : Atom F := ⟨absent F x, mem_image_of_mem (absent F) hv⟩
      exact .inr ⟨p, (pick_member F hA (p := p) rfl).mpr hx, mem_filter.mpr ⟨hv, rfl⟩⟩

variable {F}

/-- A minimal member of a meet-closed family is its common intersection. -/
theorem common_mem (hc : Closed F) (hne : F.Nonempty) : common F ∈ F := by
  obtain ⟨A, ha, hmin⟩ := F.exists_minimal hne
  have he : common F = A := by
    ext x
    rw [mem_common]
    constructor
    · exact fun h => h A ha
    · intro hx B hb
      have hle : A ⊆ A ∩ B := hmin (hc _ ha _ hb).2 inter_subset_left
      exact (mem_inter.mp (hle hx)).2
  rwa [he]

omit [Fintype α] in
/-- The other endpoint is the union of all rows. -/
theorem union_mem (hc : Closed F) (hne : F.Nonempty) : F.biUnion id ∈ F := by
  obtain ⟨A, ha, hmax⟩ := F.exists_maximal hne
  have he : F.biUnion id = A := by
    apply Subset.antisymm
    · apply biUnion_subset.mpr
      intro B hb
      have hle : A ∪ B ⊆ A := hmax (hc _ ha _ hb).1 subset_union_left
      exact subset_union_right.trans hle
    · exact subset_biUnion_of_mem id ha
  rwa [he]

theorem pick_common (hc : Closed F) (hne : F.Nonempty) : pick F (common F) = ∅ := by
  apply (coordinates F).injective
  rw [put_pick F (common_mem hc hne)]
  simp [Blocks.put, coordinates]

/-- Meet closure yields the principal ideal of every pattern. -/
theorem principal (hc : Closed F) (p : Atom F) :
    ∃ A ∈ F, ∀ q : Atom F, q ∈ pick F A ↔ q ≤ p := by
  obtain ⟨x, hx, exp⟩ := atom_witness F p
  obtain ⟨S, hs, hxs⟩ := (mem_filter.mp hx).2.2
  let G := F.filter (fun B => x ∈ B)
  obtain ⟨A, ha, hmin⟩ := G.exists_minimal ⟨S, mem_filter.mpr ⟨hs, hxs⟩⟩
  obtain ⟨haf, hxa⟩ := mem_filter.mp ha
  have hleast : ∀ B ∈ F, x ∈ B → A ⊆ B := by
    intro B hb hxb
    have hab : A ∩ B ∈ G := mem_filter.mpr ⟨(hc _ haf _ hb).2, mem_inter.mpr ⟨hxa, hxb⟩⟩
    exact (show A ⊆ A ∩ B from hmin hab inter_subset_left).trans inter_subset_right
  refine ⟨A, haf, ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨y, _, eyq⟩ := atom_witness F q
    have hya : y ∈ A := (pick_member F haf eyq).mp hq
    change q.val ⊆ p.val
    rw [← eyq, ← exp]
    intro B hb
    obtain ⟨hbf, hyb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hbf, fun hxb => hyb (hleast B hbf hxb hya)⟩
  · intro hqp
    exact (mem_ideals.mp (pick_ideal F A)) ((pick_member F haf exp).mpr hxa) hqp

/-- Any collection of generators inside an ideal is covered by a row
    still inside that ideal. The empty collection starts at the base. -/
theorem cover_generators (hc : Closed F) (hne : F.Nonempty) {I : Finset (Atom F)}
    (hi : I ∈ ideals (Atom F)) (G : Finset (Atom F)) (hg : G ⊆ I) :
    ∃ A ∈ F, G ⊆ pick F A ∧ pick F A ⊆ I := by
  induction G using Finset.induction_on with
  | empty =>
    exact ⟨_, common_mem hc hne, empty_subset _, by rw [pick_common hc hne]; exact empty_subset _⟩
  | @insert p G _ ih =>
    obtain ⟨hp, hg'⟩ := insert_subset_iff.mp hg
    obtain ⟨A, ha, hga, hai⟩ := ih hg'
    obtain ⟨B, hb, hprin⟩ := principal hc p
    have hu := (hc _ ha _ hb).1
    have he : pick F (A ∪ B) = pick F A ∪ pick F B := by
      apply (coordinates F).injective
      rw [put_pick F hu, Blocks.put_union, put_pick F ha, put_pick F hb]
    refine ⟨A ∪ B, hu, ?_⟩
    rw [he]
    exact ⟨insert_subset (mem_union.mpr (.inr ((hprin p).mpr le_rfl)))
      (hga.trans subset_union_left),
      union_subset hai (fun q hq => mem_ideals.mp hi hp ((hprin q).mp hq))⟩

theorem pick_surjective (hc : Closed F) (hne : F.Nonempty) {I : Finset (Atom F)}
    (hi : I ∈ ideals (Atom F)) : ∃ A ∈ F, pick F A = I := by
  obtain ⟨A, ha, h₁, h₂⟩ := cover_generators hc hne hi I Subset.rfl
  exact ⟨A, ha, Subset.antisymm h₂ h₁⟩

/-- The sublattice itself is the block image of all ideals, on its
    original coordinates. No unused coordinates have to be removed first. -/
theorem represent (hc : Closed F) (hne : F.Nonempty) : F = (coordinates F).family := by
  ext A
  constructor
  · intro ha
    exact mem_image.mpr ⟨_, pick_ideal F A, put_pick F ha⟩
  · intro h
    obtain ⟨I, hi, rfl⟩ := mem_image.mp h
    obtain ⟨B, hb, rfl⟩ := pick_surjective hc hne hi
    rwa [put_pick F hb]

/-- The shift is the number of common coordinates. -/
theorem coordinate_rank (F : Finset (Finset α)) (I : Finset (Atom F)) :
    ((coordinates F).put I).card + (0 : ℤ) =
      rank (common F).card (coordinates F).weight I := by
  simp only [Blocks.put_card, add_zero, Int.natCast_add, rank]
  rfl

theorem representation_counts (hc : Closed F) (hne : F.Nonempty) :
    F.card = (ideals (Atom F)).card ∧
    (∀ z : ℤ, (F.filter fun A => (A.card : ℤ) = z).card =
      ((ideals (Atom F)).filter fun I =>
        rank (common F).card (coordinates F).weight I = z).card) := by
  constructor
  · exact (congrArg Finset.card (represent hc hne)).trans (coordinates F).family_card
  · intro z
    have h := (coordinates F).rank_count _ _ _ (coordinate_rank F) z
    simpa only [← represent hc hne, add_zero] using h

end Patterns

section Realization

/-- Reserve separate coordinates for the base and for each copy of
    every atom. The sum type separates the base from the sigma type. -/
theorem pack [Fintype P] (a : P → ℕ) (ha : ∀ p, 0 < a p) (b m : ℕ)
    (hroom : b + mass a univ ≤ m) :
    ∃ B : Blocks P (Fin m), B.base.card = b ∧ B.weight = a := by
  let T := Fin b ⊕ (Σ p : P, Fin (a p))
  have hs : Fintype.card T ≤ Fintype.card (Fin m) := by
    simpa only [T, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, mass] using hroom
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  let c : Fin b → Fin m := fun i => e (.inl i)
  let d : ∀ p, Fin (a p) → Fin m := fun p i => e (.inr ⟨p, i⟩)
  have hc : Function.Injective c := fun _ _ h => Sum.inl.inj (e.injective h)
  have hd (p : P) : Function.Injective (d p) := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (e.injective h))).2
  let B : Blocks P (Fin m) := {
    base := univ.image c
    part := fun p => univ.image (d p)
    occupied := fun p => ⟨_, mem_image_of_mem (d p) (mem_univ ⟨0, ha p⟩)⟩
    outside := by
      intro p
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, he⟩ := mem_image.mp hy
      cases e.injective he
    apart := by
      intro p q hpq
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, he⟩ := mem_image.mp hy
      exact hpq (Sigma.mk.inj (Sum.inr.inj (e.injective he))).1.symm }
  refine ⟨B, ?_, ?_⟩
  · exact (card_image_of_injective univ hc).trans (Finset.card_fin b)
  · funext p
    exact (card_image_of_injective univ (hd p)).trans (Finset.card_fin (a p))

theorem card_le_mass (a : P → ℕ) (ha : ∀ p, 0 < a p) (I : Finset P) :
    I.card ≤ mass a I := by
  classical
  unfold mass
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hn ih =>
    rw [card_insert_of_notMem hn, sum_insert hn]
    have := ha p
    omega

theorem mass_mono (a : P → ℕ) {I K : Finset P} (h : I ⊆ K) : mass a I ≤ mass a K := by
  classical
  unfold mass
  have he := sum_sdiff h (f := a)
  omega

theorem mass_strict (a : P → ℕ) (ha : ∀ p, 0 < a p) {I K : Finset P} (h : I ⊂ K) :
    mass a I < mass a K := by
  classical
  obtain ⟨p, hp, hn⟩ := (ssubset_iff_of_subset h.1).mp h
  have hd : 0 < (K \ I).card := card_pos.mpr ⟨p, mem_sdiff.mpr ⟨hp, hn⟩⟩
  have hm := card_le_mass a ha (K \ I)
  unfold mass at *
  have he := sum_sdiff h.1 (f := a)
  omega

variable [PartialOrder P] [Fintype P]

/-- It suffices to fit the two endpoint ranks. -/
theorem ranks_in_interval (a : P → ℕ) (s u : ℤ) (m : ℕ) :
    (∀ I ∈ ideals P, u ≤ rank s a I ∧ rank s a I ≤ u + m) ↔
      u ≤ s ∧ s + mass a univ ≤ u + m := by
  constructor
  · intro h
    exact ⟨by simpa [rank, mass] using (h ∅ empty_ideal).1, (h univ full_ideal).2⟩
  · rintro ⟨hl, hh⟩ I _
    have := mass_mono a (subset_univ I)
    unfold rank
    omega

/-- On m+1 consecutive ranks there are at most m atoms. -/
theorem atom_bound (a : P → ℕ) (ha : ∀ p, 0 < a p) (s u : ℤ) (m : ℕ)
    (h : ∀ I ∈ ideals P, u ≤ rank s a I ∧ rank s a I ≤ u + m) :
    Fintype.card P ≤ m := by
  obtain ⟨hl, hh⟩ := (ranks_in_interval a s u m).mp h
  have hc := card_le_mass a ha univ
  rw [card_univ] at hc
  omega

/-- Converse on exactly m ambient coordinates. The translated rank formula
    holds for all subsets and specializes to all ideals simultaneously. -/
theorem realize (a : P → ℕ) (ha : ∀ p, 0 < a p) (s u : ℤ) (m : ℕ)
    (h : ∀ I ∈ ideals P, u ≤ rank s a I ∧ rank s a I ≤ u + m) :
    ∃ B : Blocks P (Fin m),
      B.base.card = (s-u).toNat ∧ B.weight = a ∧
      (∀ I, (B.put I).card + u = rank s a I) ∧
      Closed B.family ∧ B.family.Nonempty ∧ B.family.card = (ideals P).card ∧
      (∀ z : ℤ, (B.family.filter fun S => S.card + u = z).card =
        ((ideals P).filter fun I => rank s a I = z).card) := by
  obtain ⟨hl, hh⟩ := (ranks_in_interval a s u m).mp h
  have hroom : (s-u).toNat + mass a univ ≤ m := by omega
  obtain ⟨B, hb, hw⟩ := pack a ha _ _ hroom
  have he : ∀ I, (B.put I).card + u = rank s a I := by
    intro I
    rw [B.put_card, hb, hw, rank]
    omega
  exact ⟨B, hb, hw, he, B.family_closed, B.family_nonempty, B.family_card,
    B.rank_count s u a he⟩

end Realization

section Chains
variable [PartialOrder P] [Fintype P]

/-- Comparability is by inclusion. -/
def Nested (C : Finset (Finset P)) : Prop :=
  C ⊆ ideals P ∧ ∀ I ∈ C, ∀ K ∈ C, I ⊆ K ∨ K ⊆ I

/-- Inclusion-maximal among chains of ideals. -/
def MaxChain (C : Finset (Finset P)) : Prop :=
  Nested C ∧ ∀ D, Nested D → C ⊆ D → D ⊆ C

theorem maximal_exists (P : Type) [PartialOrder P] [Fintype P] :
    ∃ C : Finset (Finset P), MaxChain C := by
  classical
  let L := (ideals P).powerset.filter Nested
  have h : (∅ : Finset (Finset P)) ∈ L := by simp [L, Nested]
  obtain ⟨C, hc, hmax⟩ := L.exists_maximal ⟨_, h⟩
  refine ⟨C, (mem_filter.mp hc).2, ?_⟩
  intro D hd hcd
  exact hmax (mem_filter.mpr ⟨mem_powerset.mpr hd.1, hd⟩) hcd

namespace MaxChain
variable {C : Finset (Finset P)} (hc : MaxChain C)
include hc

theorem contains {I : Finset P} (hi : I ∈ ideals P)
    (h : ∀ K ∈ C, I ⊆ K ∨ K ⊆ I) : I ∈ C := by
  classical
  have hn : Nested (insert I C) := by
    refine ⟨insert_subset hi hc.1.1, ?_⟩
    intro A ha B hb
    rcases mem_insert.mp ha with rfl | haC
    · rcases mem_insert.mp hb with rfl | hb
      · exact .inl Subset.rfl
      · exact h B hb
    · rcases mem_insert.mp hb with rfl | hb
      · exact (h A haC).symm
      · exact hc.1.2 A haC B hb
  exact hc.2 _ hn (subset_insert _ _) (mem_insert_self _ _)

theorem bottom : (∅ : Finset P) ∈ C :=
  hc.contains empty_ideal (fun _ _ => .inl (empty_subset _))

theorem top : (univ : Finset P) ∈ C :=
  hc.contains full_ideal (fun _ _ => .inr (subset_univ _))

theorem ordered {I K : Finset P} (hi : I ∈ C) (hk : K ∈ C) (hle : I.card ≤ K.card) :
    I ⊆ K := by
  rcases hc.1.2 I hi K hk with h | h
  · exact h
  · rw [eq_of_subset_of_card_le h hle]

theorem unique {I K : Finset P} (hi : I ∈ C) (hk : K ∈ C) (he : I.card = K.card) :
    I = K := eq_of_subset_of_card_le (hc.ordered hi hk he.le) he.ge

/-- A minimal atom in the difference with the next member produces a
    one-atom extension. Maximality forces this extension onto the chain. -/
theorem step [DecidableEq P] {I : Finset P} (hi : I ∈ C) (hlt : I.card < Fintype.card P) :
    ∃ p ∉ I, insert p I ∈ C := by
  let D := C.filter (fun K => I ⊂ K)
  have ht : univ ∈ D := by
    refine mem_filter.mpr ⟨hc.top, subset_univ _, ?_⟩
    intro h
    have hle := card_le_card h
    rw [card_univ] at hle
    omega
  obtain ⟨K, hk, hnext⟩ := D.exists_minimal ⟨_, ht⟩
  obtain ⟨hkc, hik⟩ := mem_filter.mp hk
  obtain ⟨q, hq, hqn⟩ := (ssubset_iff_of_subset hik.1).mp hik
  obtain ⟨p, hp, hmin⟩ := (K \ I).exists_minimal ⟨q, mem_sdiff.mpr ⟨hq, hqn⟩⟩
  obtain ⟨hpk, hpn⟩ := mem_sdiff.mp hp
  have hdown : insert p I ∈ ideals P := by
    apply mem_ideals.mpr
    intro x y hy hxy
    rcases mem_insert.mp hy with rfl | hy
    · by_cases hx : x ∈ I
      · exact mem_insert_of_mem hx
      · have hxk := mem_ideals.mp (hc.1.1 hkc) hpk hxy
        have hpx := hmin (mem_sdiff.mpr ⟨hxk, hx⟩) hxy
        exact mem_insert.mpr (.inl (le_antisymm hxy hpx))
    · exact mem_insert_of_mem (mem_ideals.mp (hc.1.1 hi) hy hxy)
  refine ⟨p, hpn, hc.contains hdown ?_⟩
  intro L hl
  by_cases hli : L ⊆ I
  · exact .inr (hli.trans (subset_insert _ _))
  have hil := (hc.1.2 I hi L hl).resolve_right hli
  have hld : L ∈ D := mem_filter.mpr ⟨hl, hil, hli⟩
  have hkl : K ⊆ L := (hc.1.2 K hkc L hl).elim id (hnext hld)
  exact .inl (insert_subset (hkl hpk) hil)

/-- Every ordinary level occurs. -/
theorem level (k : ℕ) (hk : k ≤ Fintype.card P) : ∃ I ∈ C, I.card = k := by
  classical
  induction k with
  | zero => exact ⟨∅, hc.bottom, card_empty⟩
  | succ k ih =>
    obtain ⟨I, hi, he⟩ := ih (by omega)
    obtain ⟨p, hp, hnew⟩ := hc.step hi (by omega)
    exact ⟨_, hnew, by rw [card_insert_of_notMem hp, he]⟩

theorem size : C.card = Fintype.card P + 1 := by
  have he : C.image Finset.card = range (Fintype.card P + 1) := by
    ext k
    rw [mem_image, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨I, _, rfl⟩
      exact I.card_le_univ
    · exact hc.level k
  have hj : Set.InjOn Finset.card (C : Set (Finset P)) :=
    fun _ hi _ hk e => hc.unique hi hk e
  rw [← card_image_of_injOn hj, he, card_range]

theorem increasing (a : P → ℕ) (ha : ∀ p, 0 < a p) (s : ℤ)
    {I K : Finset P} (hi : I ∈ C) (hk : K ∈ C) (hlt : I.card < K.card) :
    rank s a I < rank s a K := by
  have hs : I ⊂ K := ⟨hc.ordered hi hk hlt.le, fun h => hlt.not_ge (card_le_card h)⟩
  have hm := mass_strict a ha hs
  unfold rank
  omega

end MaxChain

/-- Unshifted rank support, with repeated values counted once. -/
noncomputable def support (a : P → ℕ) : Finset ℕ := (ideals P).image (mass a)

theorem support_bounds (a : P → ℕ) (ha : ∀ p, 0 < a p) :
    Fintype.card P + 1 ≤ (support a).card ∧
    (support a).card ≤ (ideals P).card ∧
    (ideals P).card ≤ 2 ^ Fintype.card P := by
  obtain ⟨C, hc⟩ := maximal_exists P
  have hj : Set.InjOn (mass a) (C : Set (Finset P)) := by
    intro I hi K hk he
    apply hc.unique hi hk
    rcases lt_trichotomy I.card K.card with h | h | h
    · have hm := hc.increasing a ha 0 hi hk h
      simp only [rank, he, lt_self_iff_false] at hm
    · exact h
    · have hm := hc.increasing a ha 0 hk hi h
      simp only [rank, he, lt_self_iff_false] at hm
  refine ⟨?_, card_image_le, ?_⟩
  · rw [← hc.size, ← card_image_of_injOn hj]
    exact card_le_card (image_mono (mass a) hc.1.1)
  · rw [← Fintype.card_finset]
    exact (ideals P).card_le_univ

/-- Support after an integer shift. -/
theorem shifted_support (a : P → ℕ) (s : ℤ) :
    (ideals P).image (rank s a) = (support a).image (fun k : ℕ => s + (k : ℤ)) := by
  rw [support, image_image]
  rfl

theorem support_endpoints (a : P → ℕ) :
    0 ∈ support a ∧ mass a univ ∈ support a ∧ ∀ k ∈ support a, k ≤ mass a univ := by
  refine ⟨mem_image.mpr ⟨∅, empty_ideal, by simp [mass]⟩,
    mem_image_of_mem (mass a) full_ideal, ?_⟩
  intro k hk
  obtain ⟨I, _, rfl⟩ := mem_image.mp hk
  exact mass_mono a (subset_univ I)

end Chains

section LinearExtensions
variable [Fintype P]

/-- A linear extension is a bijective labelling by consecutive natural
    numbers respecting the given order. Its first k labels form a prefix. -/
def initial (e : P ≃ Fin (Fintype.card P)) (k : ℕ) : Finset P :=
  univ.filter (fun x => (e x).val < k)

theorem mem_initial {e : P ≃ Fin (Fintype.card P)} {k : ℕ} {x : P} :
    x ∈ initial e k ↔ (e x).val < k := by simp [initial]

theorem initial_card (e : P ≃ Fin (Fintype.card P)) (k : ℕ) (hk : k ≤ Fintype.card P) :
    (initial e k).card = k := by
  conv_rhs => rw [← card_range k]
  apply card_bij (fun p _ => (e p).val)
  · exact fun _ hp => mem_range.mpr (mem_initial.mp hp)
  · exact fun _ _ _ _ h => e.injective (Fin.ext h)
  · intro i hi
    have hlt := mem_range.mp hi
    let j : Fin (Fintype.card P) := ⟨i, hlt.trans_le hk⟩
    refine ⟨e.symm j, mem_initial.mpr ?_, ?_⟩
    · rw [e.apply_symm_apply]
      exact hlt
    · rw [e.apply_symm_apply]

noncomputable def prefixes (e : P ≃ Fin (Fintype.card P)) : Finset (Finset P) := by
  classical
  exact (range (Fintype.card P + 1)).image (initial e)

theorem mem_prefixes {e : P ≃ Fin (Fintype.card P)} {I : Finset P} :
    I ∈ prefixes e ↔ ∃ k ≤ Fintype.card P, initial e k = I := by
  classical
  simp only [prefixes, mem_image, mem_range, Nat.lt_succ_iff]

variable [PartialOrder P]

theorem initial_ideal {e : P ≃ Fin (Fintype.card P)} (he : Monotone e) (k : ℕ) :
    initial e k ∈ ideals P := by
  apply mem_ideals.mpr
  intro x y hy hxy
  have h : (e x).val ≤ (e y).val := he hxy
  exact mem_initial.mpr (lt_of_le_of_lt h (mem_initial.mp hy))

theorem prefixes_maximal {e : P ≃ Fin (Fintype.card P)} (he : Monotone e) :
    MaxChain (prefixes e) := by
  have hm (k l : ℕ) (h : k ≤ l) : initial e k ⊆ initial e l :=
    fun _ hx => mem_initial.mpr (lt_of_lt_of_le (mem_initial.mp hx) h)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro I hi
    obtain ⟨k, _, rfl⟩ := mem_prefixes.mp hi
    exact initial_ideal he k
  · intro I hi K hk
    obtain ⟨i, _, rfl⟩ := mem_prefixes.mp hi
    obtain ⟨k, _, rfl⟩ := mem_prefixes.mp hk
    exact (le_total i k).imp (hm i k) (hm k i)
  · intro D hd hpd I hi
    have hp : initial e I.card ∈ prefixes e :=
      mem_prefixes.mpr ⟨_, I.card_le_univ, rfl⟩
    have hcard := initial_card e I.card I.card_le_univ
    have hEq : initial e I.card = I := by
      rcases hd.2 _ (hpd hp) I hi with h | h
      · exact eq_of_subset_of_card_le h hcard.ge
      · exact (eq_of_subset_of_card_le h hcard.le).symm
    rwa [← hEq]

namespace MaxChain
variable {C : Finset (Finset P)} (hc : MaxChain C)
include hc

/-- The atom inserted after level i is present precisely above that level. -/
theorem threshold (i : Fin (Fintype.card P)) :
    ∃ p : P, ∀ I ∈ C, p ∈ I ↔ i.val < I.card := by
  classical
  obtain ⟨L, hl, hcl⟩ := hc.level i.val i.isLt.le
  obtain ⟨p, hn, hnew⟩ := hc.step hl (hcl.trans_lt i.isLt)
  refine ⟨p, ?_⟩
  intro I hi
  constructor
  · intro hp
    by_contra h
    exact hn (hc.ordered hi hl (by omega) hp)
  · intro h
    have he : (insert p L).card ≤ I.card := by rw [card_insert_of_notMem hn, hcl]; omega
    exact hc.ordered hnew hi he (mem_insert_self _ _)

/-- Labelling each atom by its unique insertion step gives an actual
    linear extension, and every member of the chain is one of its prefixes. -/
theorem extension :
    ∃ e : P ≃ Fin (Fintype.card P), Monotone e ∧ C = prefixes e := by
  choose p hp using hc.threshold
  have hle (i j : Fin (Fintype.card P)) (h : p i = p j) : i.val ≤ j.val := by
    obtain ⟨I, hi, he⟩ := hc.level i.val i.isLt.le
    have hni : p i ∉ I := fun hin => (lt_irrefl i.val) (he ▸ (hp i I hi).mp hin)
    rw [h, hp j I hi, he] at hni
    exact le_of_not_gt hni
  have hinj : Function.Injective p := by
    intro i j he
    exact Fin.ext (le_antisymm (hle i j he) (hle j i he.symm))
  have hbij := (Fintype.bijective_iff_injective_and_card p).mpr
    ⟨hinj, Fintype.card_fin _⟩
  let e := (Equiv.ofBijective p hbij).symm
  have hm (x : P) (I : Finset P) (hi : I ∈ C) : x ∈ I ↔ (e x).val < I.card := by
    have hh := hp (e x) I hi
    have hex : p (e x) = x := e.symm_apply_apply x
    rwa [hex] at hh
  have hpre (I : Finset P) (hi : I ∈ C) : initial e I.card = I := by
    ext x
    exact mem_initial.trans (hm x I hi).symm
  refine ⟨e, ?_, ?_⟩
  · intro x y hxy
    change (e x).val ≤ (e y).val
    obtain ⟨I, hi, he⟩ := hc.level (e x).val (e x).isLt.le
    by_contra h
    have hy : y ∈ I := (hm y I hi).mpr (by omega)
    have hx := (hm x I hi).mp (mem_ideals.mp (hc.1.1 hi) hy hxy)
    omega
  · ext I
    rw [mem_prefixes]
    constructor
    · exact fun hi => ⟨I.card, I.card_le_univ, hpre I hi⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨K, hl, he⟩ := hc.level k hk
      rw [← he, hpre K hl]
      exact hl

end MaxChain

theorem maximal_iff_linear (C : Finset (Finset P)) :
    MaxChain C ↔ ∃ e : P ≃ Fin (Fintype.card P), Monotone e ∧ C = prefixes e := by
  constructor
  · exact MaxChain.extension
  · rintro ⟨_, he, rfl⟩
    exact prefixes_maximal he

theorem linear_extension (P : Type) [PartialOrder P] [Fintype P] :
    ∃ e : P ≃ Fin (Fintype.card P), Monotone e := by
  obtain ⟨C, hc⟩ := maximal_exists P
  obtain ⟨e, he, _⟩ := hc.extension
  exact ⟨e, he⟩

omit [Fintype P] in
/-- Apply the ordinary support bound to the induced order on a subset. -/
theorem induced_support (a : P → ℕ) (ha : ∀ p, 0 < a p) (U : Finset P) :
    U.card + 1 ≤ (support (fun p : U => a p.val)).card ∧
    (support (fun p : U => a p.val)).card ≤ (ideals U).card ∧
    (ideals U).card ≤ 2 ^ U.card := by
  simpa only [Fintype.card_coe] using
    support_bounds (fun p : U => a p.val) (fun p => ha p.val)

theorem empty_support [IsEmpty P] (a : P → ℕ) :
    ideals P = {∅} ∧ support a = {0} := by
  classical
  have h : ideals P = {∅} := by
    ext I
    have he : I = ∅ := by ext x; exact isEmptyElim x
    rw [he, mem_singleton]
    exact iff_of_true empty_ideal rfl
  exact ⟨h, by simp [support, h, mass]⟩

end LinearExtensions

#print axioms Blocks.put_union
#print axioms Blocks.put_inter
#print axioms Blocks.put_subset
#print axioms Blocks.iso
#print axioms Blocks.iso_rank
#print axioms atom_le_iff
#print axioms common_mem
#print axioms union_mem
#print axioms principal
#print axioms represent
#print axioms coordinate_rank
#print axioms representation_counts
#print axioms atom_bound
#print axioms realize
#print axioms MaxChain.increasing
#print axioms maximal_iff_linear
#print axioms linear_extension
#print axioms support_endpoints
#print axioms shifted_support
#print axioms support_bounds
#print axioms induced_support
#print axioms empty_support

end WeightedPoset
