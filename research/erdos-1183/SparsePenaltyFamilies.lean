import SparsePenaltyStrands
import LevelProductBounds
import WeightedDeletionRestrict

/-!
# From separated blocks to a family of runs

Use the charged terminal partition on each input block and then split
the terminal cells into maximal constant-intersection runs. The resulting
family covers the same levels without overlap. Its size is at most
4 D⁹ times the number of input blocks. Each atom belongs to the moving
factor in at most 2D of the runs, including runs from different blocks.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct WeightedDeletion
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P] {c d : Cell P}
variable {B S : Finset (Cell P)} {C : Finset (Finset P)} {u : Run P} {t : ℕ}

/-- Terminal cells of the chosen partition of every block. -/
def pieces (B : Finset (Cell P)) := B.biUnion fun c => (leaves c).image Leaf.cell

theorem mem_pieces :
    d ∈ pieces B ↔ ∃ c ∈ B, ∃ p ∈ leaves c, p.cell = d := by
  simp only [pieces, mem_biUnion, mem_image]

theorem piece_inside (hd : d ∈ pieces B) : ∃ c ∈ B, d.Inside c := by
  obtain ⟨c, hc, p, hp, rfl⟩ := mem_pieces.mp hd
  exact ⟨c, hc, (leaves_charged c).inside hp⟩

theorem piece_terminal (hd : d ∈ pieces B) : d.Terminal := by
  obtain ⟨c, _, p, hp, rfl⟩ := mem_pieces.mp hd
  exact (leaves_charged c).terminal p hp

theorem pieces_card (B : Finset (Cell P)) : (pieces B).card ≤ B.card * (4 * D P ^ 8) :=
  union_bound _ _ _ (fun c _ => card_image_le.trans (leaves_charged c).card_all)

theorem pieces_cover (hc : c ∈ B) (ht : c.At t) : ∃ d ∈ pieces B, d.At t := by
  obtain ⟨p, hp, hpt⟩ := (leaves_charged c).covers t ht
  exact ⟨p.cell, mem_pieces.mpr ⟨c, hc, p, hp, rfl⟩, hpt⟩

omit [PartialOrder P] in
theorem shared_cell (hs : Separated S id) (hc : c ∈ S) (hd : d ∈ S)
    (ht : c.At t) (ht' : d.At t) : c = d := by
  by_contra h
  rcases hs c hc d hd h with h | h
  · exact h.not_ge (ht'.1.trans ht.2)
  · exact h.not_ge (ht.1.trans ht'.2)

theorem pieces_separated (hs : Separated B id) : Separated (pieces B) id := by
  intro d hd e he hne
  obtain ⟨b, hb, p, hp, rfl⟩ := mem_pieces.mp hd
  obtain ⟨c, hc, q, hq, rfl⟩ := mem_pieces.mp he
  by_cases h : b = c
  · subst c
    exact (leaves_charged b).separated hp hq (fun h => hne (congrArg Leaf.cell h))
  · have hp' := (leaves_charged b).inside hp
    have hq' := (leaves_charged c).inside hq
    rcases hs _ hb _ hc h with h | h
    · exact .inl (hp'.2.trans_lt (h.trans_le hq'.1))
    · exact .inr (hq'.2.trans_lt (h.trans_le hp'.1))

/-- A terminal cell family on which the chain can be read at every level. -/
structure Readable (C : Finset (Finset P)) (S : Finset (Cell P)) : Prop where
  nested : Nested C
  separated : Separated S id
  terminal : ∀ c ∈ S, c.Terminal
  covered : ∀ c ∈ S, Run.Covered C c

def family (C : Finset (Finset P)) (S : Finset (Cell P)) : Finset (Run P) :=
  S.biUnion (Run.runs C)

theorem mem_family :
    u ∈ family C S ↔ u.parent ∈ S ∧ u ∈ Run.runs C u.parent := by
  rw [family, mem_biUnion]
  constructor
  · rintro ⟨c, hc, hu⟩
    rw [Run.parent_eq hu]
    exact ⟨hc, hu⟩
  · exact fun h => ⟨_, h.1, h.2⟩

theorem family_card (hc : Nested C) (S : Finset (Cell P)) :
    (family C S).card ≤ S.card * D P :=
  union_bound _ _ _ (fun c _ => Run.runs_card hc c)

theorem family_pieces_card (hc : Nested C) (B : Finset (Cell P)) :
    (family C (pieces B)).card ≤ B.card * (4 * D P ^ 9) := by
  refine (family_card hc (pieces B)).trans ((Nat.mul_le_mul_right _ (pieces_card B)).trans ?_)
  rw [Nat.mul_assoc, Nat.mul_assoc, ← pow_succ]

namespace Readable

theorem traced (hs : Readable C S) (hu : u ∈ family C S) : Run.Traced C u := by
  obtain ⟨hp, hr⟩ := mem_family.mp hu
  exact Run.traced hs.nested (hs.terminal _ hp) (hs.covered _ hp) hr

theorem cover (hs : Readable C S) (hc : c ∈ S) (ht : c.At t) :
    ∃ u ∈ family C S, u.cell.At t := by
  obtain ⟨u, hu, hat⟩ := Run.runs_cover (hs.covered _ hc) ht
  exact ⟨u, mem_biUnion.mpr ⟨c, hc, hu⟩, hat⟩

theorem runs_separated (hs : Readable C S) : Separated (family C S) Run.cell := by
  intro u hu v hv hne
  obtain ⟨hu', hur⟩ := mem_family.mp hu
  obtain ⟨hv', hvr⟩ := mem_family.mp hv
  by_cases h : u.parent = v.parent
  · rw [← h] at hvr
    exact Run.runs_separated hs.nested (hs.terminal _ hu') (hs.covered _ hu') _ hur _ hvr hne
  · have h₁ := (hs.traced hu).inside
    have h₂ := (hs.traced hv).inside
    rcases hs.separated _ hu' _ hv' h with h | h
    · exact .inl (h₁.2.trans_lt (h.trans_le h₂.1))
    · exact .inr (h₂.2.trans_lt (h.trans_le h₁.1))

theorem overlap (hs : Readable C S) (x : P) :
    ((family C S).filter fun u => x ∈ u.moving).card ≤ 2 * D P := by
  let T := S.filter fun c => x ∈ c.Q
  have h₂ : T.card ≤ 2 :=
    moving_overlap (M := Cell.Q) hs.separated (fun _ _ => Subset.rfl) x
  have h : (family C S).filter (fun u => x ∈ u.moving) ⊆ family C T := by
    intro u hu
    obtain ⟨hu', hx⟩ := mem_filter.mp hu
    obtain ⟨hp, hr⟩ := mem_family.mp hu'
    exact mem_family.mpr ⟨mem_filter.mpr ⟨hp, (hs.traced hu').moving_sub hx⟩, hr⟩
  exact (card_le_card h).trans ((family_card hs.nested T).trans (Nat.mul_le_mul_right _ h₂))

/-- Double counting with an arbitrary natural charge per atom. -/
theorem mass_bound (hs : Readable C S) (g : P → ℕ) :
    (∑ u ∈ family C S, mass g u.moving) ≤ 2 * D P * (∑ x, g x) := by
  have he (u : Run P) : mass g u.moving = ∑ x : P, if x ∈ u.moving then g x else 0 := by
    have hf : univ.filter (fun x => x ∈ u.moving) = u.moving := by ext; simp
    rw [← sum_filter, hf]
    rfl
  simp_rw [he]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hs.overlap x)

end Readable

#print axioms pieces_separated
#print axioms family_pieces_card
#print axioms Readable.cover
#print axioms Readable.runs_separated
#print axioms Readable.overlap
#print axioms Readable.mass_bound
end SparsePenalty
