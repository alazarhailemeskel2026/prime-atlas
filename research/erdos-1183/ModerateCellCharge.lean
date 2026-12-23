import ModerateCellProducts

/-!
# The total length charged within one cell

Every contributing leaf has pad ⌊g/(4Ψ)⌋ at least one. The reciprocal
path bound pays for these pads and the extra unit per leaf. The two
switches of an atom pay for all moving occurrences, with only the mass
inside the parent moving set charged. The same proof applies in both
the primary and the secondary order.
-/

set_option autoImplicit false
namespace SumsetModerate.Cells
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [PartialOrder P] {α : Type}
variable {c : Cell P} {g : ℕ} {a : P → ℕ} {C w R : ℝ}

/-- The support of the charge is the parent's moving set. -/
theorem moving_mass (c : Cell P) (a : P → ℕ) :
    (∑ p ∈ leaves c, mass a p.cell.Q) ≤ 2 * mass a c.Q := by
  let a' := fun x => if x ∈ c.Q then a x else 0
  have ht : mass a' univ = mass a c.Q := by
    unfold mass a'
    rw [← sum_filter]
    simp
  have he (p : Leaf P) (hp : p ∈ leaves c) : mass a p.cell.Q = mass a' p.cell.Q := by
    apply sum_congr rfl
    intro x hx
    exact (if_pos (moving_inside hp hx)).symm
  rw [sum_congr rfl he, ← ht]
  exact (leaves_charged c).toPartition.mass_bound a'

theorem pad_sum (c : Cell P) (g : ℕ) :
    (∑ p ∈ leaves c, g / (4*p.Ψ)) ≤ g := by
  have he (p : Leaf P) :
      ((4 * (g / (4*p.Ψ)) : ℕ) : ℝ) ≤ (g : ℝ) * (1 / (p.Ψ : ℝ)) := by
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < p.Ψ from psi_pos _))).mpr
    have h : 4 * (g / (4*p.Ψ)) * p.Ψ ≤ g := by
      rw [mul_comm 4, mul_assoc]
      exact Nat.div_mul_le_self _ _
    exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left (leaves_charged c).reciprocal_psi (Nat.cast_nonneg g)
  rw [mul_sum,mul_comm (g : ℝ) 4] at hm
  have hi := (sum_le_sum (s := leaves c) (fun p _ => he p)).trans hm
  have hn : (∑ p ∈ leaves c, 4 * (g / (4*p.Ψ))) ≤ 4*g := by exact_mod_cast hi
  rw [← mul_sum] at hn
  exact Nat.le_of_mul_le_mul_left hn (by decide)

theorem used_lengths {S : Finset (Leaf P)} (hs : S ⊆ leaves c)
    (hp : ∀ p ∈ S, 4*p.Ψ ≤ g) (a : P → ℕ) :
    (∑ p ∈ S, (g / (4*p.Ψ) + 1 + mass a p.cell.Q)) ≤ 2 * (g + mass a c.Q) := by
  have hp' (p) (h : p ∈ S) : 1 ≤ g / (4*p.Ψ) :=
    Nat.div_pos (hp p h) (Nat.mul_pos (by decide) (psi_pos _))
  have ha : (∑ p ∈ S, g / (4*p.Ψ)) ≤ g :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans (pad_sum c g)
  have hb : (∑ p ∈ S, mass a p.cell.Q) ≤ 2 * mass a c.Q :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans (moving_mass c a)
  have hc : (∑ _ ∈ S, 1) ≤ g := (sum_le_sum hp').trans ha
  rw [sum_add_distrib,sum_add_distrib]
  omega

/-- Sum a uniform bound on any subcollection of contributing rows. -/
theorem leaf_bound (V : Leaf P → Finset α)
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hp : ∀ p ∈ leaves c, (V p).Nonempty → 4*p.Ψ ≤ g ∧
      ((V p).card : ℝ) ≤ C*w*(((g/(4*p.Ψ) : ℕ) : ℝ) + 1 + mass a p.cell.Q)*R) :
    (∑ p ∈ leaves c, ((V p).card : ℝ)) ≤ 2*C*w*((g : ℝ) + mass a c.Q)*R := by
  let S := (leaves c).filter fun p => (V p).Nonempty
  have hs : S ⊆ leaves c := filter_subset _ _
  have he : (∑ p ∈ S, ((V p).card : ℝ)) = ∑ p ∈ leaves c, ((V p).card : ℝ) := by
    apply sum_subset hs
    intro p h hn
    have hz : V p = ∅ := not_nonempty_iff_eq_empty.mp (fun h' => hn (mem_filter.mpr ⟨h,h'⟩))
    simp [hz]
  have hb := used_lengths hs (fun p h => (hp p (hs h) (mem_filter.mp h).2).1) a
  have hb' : (∑ p ∈ S, (((g/(4*p.Ψ) : ℕ) : ℝ) + 1 + mass a p.cell.Q)) ≤
      2 * ((g : ℝ) + mass a c.Q) := by exact_mod_cast hb
  rw [← he]
  refine (sum_le_sum (s := S) (fun p h => (hp p (hs h) (mem_filter.mp h).2).2)).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (mul_nonneg hC hw)) hR).trans_eq
    (by ring)

private theorem collect [DecidableEq α] {D Z : Finset α} {V : Leaf P → Finset α}
    (hc : D ⊆ ((leaves c).biUnion V) ∪ Z) :
    (D.card : ℝ) ≤ (∑ p ∈ leaves c, ((V p).card : ℝ)) + Z.card := by
  have h : D.card ≤ (∑ p ∈ leaves c, (V p).card) + Z.card :=
    ((card_le_card hc).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right card_biUnion_le _)
  exact_mod_cast h

/-- Charge the common central set only if a contributing leaf needs
it. The estimate allows overlaps between this set and paid rows. -/
theorem primary_bound {C' : ℝ} (D : Finset (Finset P)) (c : Cell P) (g : ℕ)
    (payAll : Leaf P → Prop) (hD : ∀ I ∈ D, c.At I.card)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hp : ∀ p ∈ leaves c,
      let V := atLeaf (if payAll p then D else D \ c.central) p
      V.Nonempty → 4*p.Ψ ≤ g ∧
      (V.card : ℝ) ≤ C*w*(((g/(4*p.Ψ) : ℕ) : ℝ) + 1 + mass a p.cell.Q)*R)
    (hc : (∃ p ∈ leaves c, ¬ payAll p ∧ (atLeaf D p).Nonempty) →
      ((D ∩ c.central).card : ℝ) ≤ C'*w*((g : ℝ) + mass a c.Q)*R) :
    (D.card : ℝ) ≤ (2*C+C')*w*((g : ℝ) + mass a c.Q)*R := by
  let V := fun p => atLeaf (if payAll p then D else D \ c.central) p
  let need := ∃ p ∈ leaves c, ¬ payAll p ∧ (atLeaf D p).Nonempty
  let Z := if need then D ∩ c.central else ∅
  have hz : (Z.card : ℝ) ≤ C'*w*((g : ℝ) + mass a c.Q)*R := by
    by_cases h : need
    · rw [show Z = D ∩ c.central from if_pos h]
      exact hc h
    rw [show Z = ∅ from if_neg h,card_empty,Nat.cast_zero]
    positivity

  have hu : D ⊆ ((leaves c).biUnion V) ∪ Z := by
    intro J hj
    obtain ⟨p,hl,ht⟩ := (leaves_charged c).covers _ (hD J hj)
    by_cases h : payAll p
    · refine mem_union_left _ (mem_biUnion.mpr ⟨p,hl,?_⟩)
      rw [show V p = atLeaf D p by simp [V,h]]
      exact mem_atLeaf.mpr ⟨hj,ht⟩
    by_cases h' : J ∈ c.central
    · have hn : need := ⟨p,hl,h,J,mem_atLeaf.mpr ⟨hj,ht⟩⟩
      rw [show Z = D ∩ c.central from if_pos hn]
      exact mem_union_right _ (mem_inter.mpr ⟨hj,h'⟩)
    refine mem_union_left _ (mem_biUnion.mpr ⟨p,hl,?_⟩)
    rw [show V p = atLeaf (D \ c.central) p by simp [V,h]]
    exact mem_atLeaf.mpr ⟨mem_sdiff.mpr ⟨hj,h'⟩,ht⟩
  exact ((collect hu).trans (add_le_add (leaf_bound V hC hw hR hp) hz)).trans_eq (by ring)

/-- Charge all secondary rows to terminal pieces in one secondary
cell. Weights here are indexed by the first moving order. -/
theorem secondary_bound (c : Cell P) (D : Finset (Finset P)) (e : Cell ↥c.Q₀) (g : ℕ)
    {a : ↥c.Q₀ → ℕ} (hD : ∀ I ∈ D, e.At (piece c.Q₀ I).card)
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hp : ∀ p ∈ leaves e,
      let V := atSecondary c D p
      V.Nonempty → 4*p.Ψ ≤ g ∧
      (V.card : ℝ) ≤ C*w*(((g/(4*p.Ψ) : ℕ) : ℝ) + 1 + mass a p.cell.Q)*R) :
    (D.card : ℝ) ≤ 2*C*w*((g : ℝ) + mass a e.Q)*R := by
  have hu : D ⊆ ((leaves e).biUnion (atSecondary c D)) ∪ ∅ := by
    intro J hj
    obtain ⟨p,hl,ht⟩ := (leaves_charged e).covers _ (hD J hj)
    exact mem_union_left _ (mem_biUnion.mpr ⟨p,hl,mem_atSecondary.mpr ⟨hj,ht⟩⟩)
  have h := collect hu
  rw [card_empty,Nat.cast_zero,add_zero] at h
  exact h.trans (leaf_bound (atSecondary c D) hC hw hR hp)

#print axioms moving_mass
#print axioms pad_sum
#print axioms leaf_bound
#print axioms primary_bound
#print axioms secondary_bound
end
end SumsetModerate.Cells
