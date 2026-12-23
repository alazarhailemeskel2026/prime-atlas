import PilotRegularRepresentatives

/-!
# Counting separated representatives

Select the first, last, and penultimate cells by their lower centers.
At least one earlier list atom is free at the penultimate cell. It
persists through every intervening cell, giving two recursive instances
with one fewer eligible atom. The exact bound is 4·2^k − 3.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open WeightedPoset WeightedLevel LevelProduct
namespace Cells

variable {P : Type} [Fintype P] [PartialOrder P] {a : P → ℕ}
  {f : ℕ → Cell P} {S : Finset ℕ} {L : ℕ → Finset P} {R : Finset P} {δ w k : ℕ}

private theorem one_left (hd : w < δ) (hs : Spaced a f S δ)
    (h : Lists a f S L R 0 w) : S.card ≤ 1 := by
  have hz (i : ℕ) (hi : i ∈ S) : mass a (L i) = 0 := by
    have hc := (card_le_card (h.subset i hi)).trans (h.count i hi)
    have he : L i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    simp [he, mass]
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hn
  have h₁ := h.common i hi j hj
  have h₂ := h.common j hj i hi
  have hi' := hz i hi
  have hj' := hz j hj
  rcases le_total (center a (f i)) (center a (f j)) with hle | hle
  · have := (hs i hi j hj hn hle).2
    omega
  · have := (hs j hj i hi (Ne.symm hn) hle).2
    omega

private theorem middle {m p i : ℕ} {x : P}
    (h₁ : (f m).hi < (f i).lo) (h₂ : (f i).hi < (f p).lo)
    (hx : x ∈ (f m).H) (hp : x ∉ A P (f p).lo) :
    x ∈ (f i).H := by
  have h₃ := (Cell.mem_H.mp hx).1
  have h₄ := mt A_switch.mpr hp
  have h₅ := (f m).ordered
  exact Cell.mem_H.mpr ⟨by omega,by omega⟩

/-- Any eligible system of lists has at most 4·2^k − 3 separated cells. -/
theorem representatives (hd : w < δ) (hs : Spaced a f S δ)
    (h : Lists a f S L R k w) : S.card + 3 ≤ 4 * 2 ^ k := by
  induction k generalizing S L R with
  | zero =>
    have h₀ := one_left hd hs h
    rw [pow_zero]
    omega
  | succ k ih =>
    by_cases hsmall : S.card ≤ 3
    · have h₁ : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    let v := fun i => center a (f i)
    obtain ⟨m, hm, hmin⟩ := S.exists_min_image v (card_pos.mp (by omega))
    let T := S.erase m
    have ht : T.card + 1 = S.card := card_erase_add_one hm
    have ht' : T ⊆ S := erase_subset _ _
    obtain ⟨q, hq, hmax⟩ := T.exists_max_image v (card_pos.mp (by omega))
    let V := T.erase q
    have hv : V.card + 1 = T.card := card_erase_add_one hq
    have hv' : V ⊆ T := erase_subset _ _
    have hvs := hv'.trans ht'
    obtain ⟨p, hp, hpen⟩ := V.exists_max_image v (card_pos.mp (by omega))
    let D := V.erase p
    have hu : D.card + 1 = V.card := card_erase_add_one hp
    have hu' : D ⊆ V := erase_subset _ _
    have hds := hu'.trans hvs
    have hmp := (hs m hm p (hvs hp) (Ne.symm (mem_erase.mp (hv' hp)).1) (hmin p (hvs hp))).1
    have hpq := (hs p (hvs hp) q (ht' hq) (mem_erase.mp hp).1 (hmax p (hv' hp))).2
    have hl : (f m).lo ≤ (f p).lo := (f m).ordered.trans hmp.le
    obtain ⟨x,hx,hfree⟩ := h.free hd hm (ht' hq) hl hpq
    obtain ⟨hxH,hxR⟩ := mem_inter.mp (h.subset m hm hx)
    have hpersist (i : ℕ) (hi : i ∈ D) : x ∈ (f i).H := by
      have hmi := (hs m hm i (hds hi)
        (Ne.symm (mem_erase.mp (hv' (hu' hi))).1) (hmin i (hds hi))).1
      have hip := (hs i (hds hi) p (hvs hp) (mem_erase.mp hi).1 (hpen i (hu' hi))).1
      exact middle hmi hip hxH hfree
    let Z := fun i => x ∈ L i
    let D₁ := D.filter Z
    let D₂ := D.filter fun i => ¬ Z i
    have h₁ : D₁ ⊆ D := filter_subset _ _
    have h₂ : D₂ ⊆ D := filter_subset _ _
    have h₁' := h₁.trans hds
    have h₂' := h₂.trans hds
    have l := h.peel hxR h₁' (fun i hi => hpersist i (h₁ hi))
      (fun _ hi _ hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    have u := h.peel hxR h₂' (fun i hi => hpersist i (h₂ hi))
      (fun _ hi _ hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    have hleft := ih (hs.restrict h₁') l
    have hright := ih (hs.restrict h₂') u
    have hparts : D₁.card + D₂.card = D.card := by
      simpa only [D₁, D₂, sum_const, smul_eq_mul, mul_one] using
        sum_filter_add_sum_filter_not D Z (fun _ => (1:ℕ))
    rw [pow_succ]
    omega

#print axioms representatives
end Cells
end PilotRegular
