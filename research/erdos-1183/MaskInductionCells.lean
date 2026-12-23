import MaskInductionCharges
import LevelProductBounds
import Mathlib.Data.Nat.Log

/-!
# Initial cells and switch charges

Write 2^j for a band and d for the reciprocal of the relative cutoff.
An initial cell may start at zero or at a switch of an atom whose
weight times d is at least 2^j. At each band its cells are disjoint
and its used cells have a persistent atom in that band.

The band total is bounded by summing a geometric series for each
atom. We use the charged partitions of the initial cells to control
the padding of selected leaves. Overlap and moving weights are then
counted separately at each fixed label.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {I : Window} {A : ℤ → Prop} {d : ℕ}

/-- Upper tail of the active weights above the j-th band. -/
def higher (H : Candidate) (j t : ℕ) :=
  (U H.carrier t).filter fun x => 2^(j+1) ≤ H.weight x

def heavy (H : Candidate) (d j : ℕ) :=
  univ.filter fun x => 2^j ≤ d * H.weight x

def Occupied (H : Candidate) (j : ℕ) (V : Finset H.carrier) :=
  ∃ x ∈ V, 2^j ≤ H.weight x ∧ H.weight x < 2^(j+1)

/-- Cutting just before the switches of the heavy atoms yields this
    description of the used cells. An arbitrary charged partition is
    attached to each such cell. -/
structure Cells (H : Candidate) (d : ℕ) where
  ids : Finset ℕ
  base : ℕ → Cell H.carrier
  band : ℕ → ℕ
  leaves : ℕ → Finset (Leaf H.carrier)
  positive : 1 ≤ d
  occupied : ∀ i ∈ ids, Occupied H (band i) (base i).H
  persistent : ∀ i ∈ ids, ∀ x ∈ heavy H d (band i), ∀ t,
    (base i).At t → x ∈ U H.carrier t → x ∈ (base i).H
  starts : ∀ i ∈ ids, (base i).lo = 0 ∨
    ∃ x ∈ heavy H d (band i), (base i).lo = first x ∨ (base i).lo = last x + 1
  unique : ∀ i ∈ ids, ∀ j ∈ ids, band i = band j →
    ∀ t, (base i).At t → (base j).At t → i = j
  partition : ∀ i ∈ ids, Charged (base i) (leaves i)

private theorem dyadic_sum (S : Finset ℕ) (w : ℕ) (hs : ∀ j ∈ S, 2^j ≤ w) :
    ∑ j ∈ S, 2^j ≤ 2*w := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    exact Nat.zero_le _
  let k := S.max' h
  have hk := hs k (S.max'_mem h)
  have sub : S ⊆ range (k+1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (S.le_max' j hj))
  have he (m : ℕ) : (∑ j ∈ range m, (2:ℕ)^j) + 1 = 2^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ]; omega
  have he' := he (k+1)
  rw [pow_succ] at he'
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans ?_
  omega

namespace Cells
variable (B : Cells H d)

/-- Distinct starts at a fixed band are drawn from the two switches
    of the corresponding heavy atoms, or the initial level zero. -/
theorem count (j : ℕ) :
    (B.ids.filter (fun i => B.band i = j)).card ≤ 3 * (heavy H d j).card := by
  let S := B.ids.filter fun i => B.band i = j
  let F := heavy H d j
  let slots := insert 0 (F.image first ∪ F.image (fun x => last x + 1))
  rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · exact (card_eq_zero.mpr h).le.trans (Nat.zero_le _)
  obtain ⟨hi', he⟩ := mem_filter.mp hi
  obtain ⟨x, _, hx, _⟩ := B.occupied i hi'
  rw [he] at hx
  have hf : 0 < F.card := card_pos.mpr ⟨x, mem_filter.mpr
    ⟨mem_univ _, hx.trans (Nat.le_mul_of_pos_left _ B.positive)⟩⟩
  have hinj : S.card ≤ slots.card := by
    apply card_le_card_of_injOn (fun i => (B.base i).lo)
    · intro k hk
      obtain ⟨hk, he⟩ := mem_filter.mp hk
      rcases B.starts k hk with hz | ⟨x, hx, h⟩
      · exact mem_insert.mpr (.inl hz)
      rw [he] at hx
      apply mem_insert_of_mem
      apply mem_union.mpr
      rcases h with h | h
      · exact .inl (mem_image.mpr ⟨x, hx, h.symm⟩)
      · exact .inr (mem_image.mpr ⟨x, hx, h.symm⟩)
    intro a ha b hb e
    obtain ⟨ha, ea⟩ := mem_filter.mp ha
    obtain ⟨hb, eb⟩ := mem_filter.mp hb
    change (B.base a).lo = (B.base b).lo at e
    exact B.unique a ha b hb (ea.trans eb.symm) _ (B.base a).lo_at
      (e.symm ▸ (B.base b).lo_at)
  have h₁ := card_insert_le 0 (F.image first ∪ F.image (fun x => last x + 1))
  have h₂ := card_union_le (F.image first) (F.image (fun x => last x + 1))
  have h₃ : (F.image first).card ≤ F.card := card_image_le
  have h₄ : (F.image (fun x => last x + 1)).card ≤ F.card := card_image_le
  change S.card ≤ 3 * F.card
  unfold slots at hinj
  omega

/-- Sum of g over all used cells, with an explicit constant. -/
theorem band_sum :
    ∑ i ∈ B.ids, (2:ℕ)^(B.band i) ≤ 6 * d * WeightedPoset.mass H.weight univ := by
  let J := B.ids.image B.band
  have hm : ∀ i ∈ B.ids, B.band i ∈ J := fun _ hi => mem_image_of_mem B.band hi
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j ∈ J, 3 * ∑ _x ∈ heavy H d j, (2:ℕ)^j := by
      apply sum_le_sum
      intro j _
      have e : (∑ i ∈ B.ids with B.band i = j, (2:ℕ)^B.band i) =
          ∑ i ∈ B.ids with B.band i = j, (2:ℕ)^j := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      rw [e, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (B.count j)
    _ ≤ _ := by
      unfold heavy WeightedPoset.mass
      rw [← mul_sum]
      simp_rw [sum_filter]
      rw [sum_comm, mul_sum, mul_sum]
      apply sum_le_sum
      intro x _
      rw [← sum_filter]
      have h : (∑ j ∈ J with 2^j ≤ d * H.weight x, 2^j) ≤ 2 * (d * H.weight x) :=
        dyadic_sum _ _ (fun _ hj => (mem_filter.mp hj).2)
      exact (Nat.mul_le_mul_left 3 h).trans (le_of_eq (by ring))

/-- Central products are recorded once as none, actual leaves as some. -/
def options (i : ℕ) : Finset (Option (Leaf H.carrier)) :=
  insert none ((B.leaves i).image some)

def pad (i : ℕ) : Option (Leaf H.carrier) → ℕ
  | none => 4 * 2^(B.band i)
  | some p => 2^(B.band i) / p.Ψ

theorem leaf_pads (i : ℕ) (hi : i ∈ B.ids) :
    ∑ p ∈ B.leaves i, B.pad i (some p) ≤ 4 * 2^(B.band i) := by
  let g := (2:ℕ) ^ (B.band i)
  have he (p : Leaf H.carrier) :
      (B.pad i (some p) : ℝ) ≤ g * (1 / (p.Ψ : ℝ)) := by
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < p.Ψ from psi_pos _))).mpr
    exact_mod_cast Nat.div_mul_le_self g p.Ψ
  have hm := mul_le_mul_of_nonneg_left (B.partition i hi).reciprocal_psi
    (show 0 ≤ (g : ℝ) from Nat.cast_nonneg _)
  rw [mul_sum] at hm
  have hn := (sum_le_sum (s := B.leaves i) fun p _ => he p).trans hm
  rw [mul_comm (g : ℝ) 4] at hn
  exact_mod_cast hn

theorem cell_pads (i : ℕ) (hi : i ∈ B.ids) :
    ∑ p ∈ B.options i, B.pad i p ≤ 8 * 2^(B.band i) := by
  have hnone : none ∉ (B.leaves i).image some := by simp
  rw [options, sum_insert hnone, sum_image (fun _ _ _ _ h => Option.some.inj h)]
  change 4 * 2^(B.band i) + _ ≤ _
  have := B.leaf_pads i hi
  omega

end Cells

/-- The products retained for a given estimate. The same numerical
    parameters may occur more than once, but every contributing
    central product or leaf is counted only once. -/
structure Selection {H : Candidate} {d : ℕ} (B : Cells H d) (S : Finset ℕ) where
  parent : ℕ → ℕ
  choice : ℕ → Option (Leaf H.carrier)
  belongs : ∀ i ∈ S, parent i ∈ B.ids
  valid : ∀ i ∈ S, choice i ∈ B.options (parent i)
  unique : ∀ i ∈ S, ∀ j ∈ S, parent i = parent j → choice i = choice j → i = j

namespace Selection

variable {B : Cells H d} {S D : Finset ℕ} {i j t b : ℕ} (L : Selection B S)

def cell (i : ℕ) :=
  match L.choice i with
  | none => B.base (L.parent i)
  | some p => p.cell

def band (i : ℕ) := B.band (L.parent i)

def pad (i : ℕ) := B.pad (L.parent i) (L.choice i)

theorem some_mem {p : Leaf H.carrier} (hi : i ∈ S) (e : L.choice i = some p) :
    p ∈ B.leaves (L.parent i) := by
  simpa [Cells.options, e] using L.valid i hi

theorem inside (hi : i ∈ S) : (L.cell i).Inside (B.base (L.parent i)) := by
  unfold cell
  cases h : L.choice i with
  | none => exact Cell.inside_self _
  | some p =>
    exact (B.partition _ (L.belongs _ hi)).toPartition.inside (L.some_mem hi h)

theorem occupied (hi : i ∈ S) (ht : (L.cell i).At t) :
    Occupied H (L.band i) (U H.carrier t) := by
  obtain ⟨x, hx, h⟩ := B.occupied _ (L.belongs _ hi)
  exact ⟨x, Cell.H_active ((L.inside hi).at_parent ht) hx, h⟩


theorem higher_subset (hi : i ∈ S) (ht : (L.cell i).At t) :
    higher H (L.band i) t ⊆ (L.cell i).H := by
  intro x hx
  obtain ⟨ha, hw⟩ := mem_filter.mp hx
  have hj : 2^(L.band i) ≤ 2^(L.band i + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hh : x ∈ heavy H d (L.band i) := mem_filter.mpr
    ⟨mem_univ _, hj.trans (hw.trans (Nat.le_mul_of_pos_left _ B.positive))⟩
  exact (L.inside hi).persistent
    (B.persistent _ (L.belongs _ hi) x hh _ ((L.inside hi).at_parent ht) ha)

theorem identify (hi : i ∈ S) (hj : j ∈ S) (hti : (L.cell i).At t)
    (htj : (L.cell j).At t) (hb : L.band i = L.band j)
    (hk : (L.choice i).isSome = (L.choice j).isSome) : i = j := by
  have hp : L.parent i = L.parent j := B.unique _ (L.belongs _ hi) _ (L.belongs _ hj)
    hb t ((L.inside hi).at_parent hti) ((L.inside hj).at_parent htj)
  apply L.unique i hi j hj hp
  cases h₁ : L.choice i <;> cases h₂ : L.choice j
  · rfl
  · simp [h₁,h₂] at hk
  · simp [h₁,h₂] at hk
  · have hi' := L.some_mem hi h₁
    rw [hp] at hi'
    simp only [cell, h₁] at hti
    simp only [cell, h₂] at htj
    exact congrArg some ((B.partition _ (L.belongs _ hj)).unique
      _ hi' _ (L.some_mem hj h₂) _ hti htj)

/-- The total padding bound holds on every subcollection. -/
theorem padding (h : D ⊆ S) :
    ∑ i ∈ D, L.pad i ≤ 48 * d * WeightedPoset.mass H.weight univ := by
  have hm : ∀ i ∈ D, L.parent i ∈ B.ids := fun _ hi => L.belongs _ (h hi)
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ B.ids, 8 * 2^(B.band k) := by
      apply sum_le_sum
      intro k hk
      let T := D.filter fun i => L.parent i = k
      have ht : T.image L.choice ⊆ B.options k := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
        obtain ⟨hi, he⟩ := mem_filter.mp hi
        exact he ▸ L.valid i (h hi)
      have hinj : T.toSet.InjOn L.choice := by
        intro i hi j hj e
        obtain ⟨hi, ei⟩ := mem_filter.mp hi
        obtain ⟨hj, ej⟩ := mem_filter.mp hj
        exact L.unique i (h hi) j (h hj) (ei.trans ej.symm) e
      refine le_trans ?_ (B.cell_pads k hk)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _))
      rw [sum_image hinj]
      apply sum_le_sum
      intro i hi
      rw [pad, (mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [← mul_sum]
      exact (Nat.mul_le_mul_left 8 B.band_sum).trans (le_of_eq (by ring))

/-- For scale errors b is the exponent of the largest active band.
    For padded products b counts the atoms above the selected band. -/
def Within (D : Finset ℕ) (b : ℕ) :=
  (∀ i ∈ D, L.band i ≤ b) ∨
  (∀ i ∈ D, ∀ t, (L.cell i).At t → (higher H (L.band i) t).card ≤ b)

theorem Within.restrict {L : Selection B S} {R : Finset ℕ}
    (h : L.Within D b) (hs : R ⊆ D) : L.Within R b :=
  h.imp (fun f _ hi => f _ (hs hi)) (fun f _ hi => f _ (hs hi))

/-- At a common level every larger occupied band supplies a different
    atom above the lowest one. -/
theorem band_count (hd : D ⊆ S) (ht : ∀ i ∈ D, (L.cell i).At t)
    (hb : L.Within D b) : (D.image L.band).card ≤ b+1 := by
  rcases hb with hb | hb
  · have sub : D.image L.band ⊆ range (b+1) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (hb i hi))
    exact (card_le_card sub).trans (card_range _).le
  rcases D.eq_empty_or_nonempty with he | he
  · simp [he]
  obtain ⟨i, hi, hm⟩ := D.exists_min_image L.band he
  let R := higher H (L.band i) t
  let e := fun x => Nat.log 2 (H.weight x)
  have hsub : D.image L.band ⊆ insert (L.band i) (R.image e) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    rcases (hm k hk).eq_or_lt with he | hlt
    · exact mem_insert.mpr (.inl he.symm)
    obtain ⟨x, hx, hlo, hup⟩ := L.occupied (hd hk) (ht k hk)
    have hl := (Nat.pow_le_pow_right (show 0 < 2 by decide) hlt).trans hlo
    exact mem_insert_of_mem (mem_image.mpr
      ⟨x, mem_filter.mpr ⟨hx,hl⟩, Nat.log_eq_of_pow_le_of_lt_pow hlo hup⟩)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (hb i hi t (ht i hi))) _))

/-- The terminal-only overlap used in projected packing. -/
theorem terminal_overlap (hd : D ⊆ S) (hb : L.Within D b)
    (hk : ∀ i ∈ D, (L.choice i).isSome = true) (t : ℕ) :
    (D.filter fun i => (L.cell i).At t).card ≤ b+1 := by
  let T := D.filter fun i => (L.cell i).At t
  have hsub : T ⊆ D := filter_subset _ _
  have ht : ∀ i ∈ T, (L.cell i).At t := fun _ hi => (mem_filter.mp hi).2
  have hinj : T.toSet.InjOn L.band := by
    intro i hi j hj he
    exact L.identify (hd (hsub hi)) (hd (hsub hj)) (ht i hi) (ht j hj) he
      ((hk _ (hsub hi)).trans (hk _ (hsub hj)).symm)
  exact (card_image_of_injOn hinj).symm.le.trans
    (L.band_count (hsub.trans hd) ht (hb.restrict hsub))

/-- At most two charges per band at one level. -/
theorem overlap (hd : D ⊆ S) (hb : L.Within D b) (t : ℕ) :
    (D.filter fun i => (L.cell i).At t).card ≤ 2*(b+1) := by
  let T := D.filter fun i => (L.cell i).At t
  have hsub : T ⊆ D := filter_subset _ _
  have ht : ∀ i ∈ T, (L.cell i).At t := fun _ hi => (mem_filter.mp hi).2
  have hcard : T.card ≤ ((univ : Finset Bool) ×ˢ T.image L.band).card := by
    apply card_le_card_of_injOn (fun i => ((L.choice i).isSome, L.band i))
    · intro i hi
      exact mem_product.mpr ⟨mem_univ _, mem_image_of_mem _ hi⟩
    intro i hi j hj he
    exact L.identify (hd (hsub hi)) (hd (hsub hj)) (ht i hi) (ht j hj)
      (congrArg Prod.snd he) (congrArg Prod.fst he)
  rw [card_product, card_univ, Fintype.card_bool] at hcard
  exact hcard.trans (Nat.mul_le_mul_left 2
    (L.band_count (hsub.trans hd) ht (hb.restrict hsub)))

/-- Move each atom to one of its two switches. This also covers Q₀,
    since the free part of a central cell is contained in Q. -/
theorem occurrences (hd : D ⊆ S) (hb : L.Within D b)
    (M : ℕ → Finset H.carrier) (hm : ∀ i ∈ D, M i ⊆ (L.cell i).Q) (x : H.carrier) :
    (D.filter fun i => x ∈ M i).card ≤ 4*(b+1) := by
  have hs : D.filter (fun i => x ∈ M i) ⊆
      D.filter (fun i => (L.cell i).At (first x)) ∪
      D.filter (fun i => (L.cell i).At (last x+1)) := by
    intro i hi
    obtain ⟨hi, hx⟩ := mem_filter.mp hi
    rcases Cell.Q_switch (hm i hi hx) with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi, h.1.le, h.2⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi, h.1.le, h.2⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  exact (Nat.add_le_add (L.overlap hd hb _) (L.overlap hd hb _)).trans
    (le_of_eq (by ring))

/-- Unit terms can be paid at the first level of the selected cell. -/
theorem units (hd : D ⊆ S) (hb : L.Within D b) (ha : H.Admissible I.l I.n A) :
    D.card ≤ 2*(b+1)*I.n := by
  let f := fun i => (L.cell i).lo
  have hm : D.toSet.MapsTo f (range I.n) := by
    intro i _
    have ht := (L.cell i).lo_at.bound
    have hcard := ha.atom_bound
    have hpos := ha.length_pos
    apply mem_range.mpr
    unfold f
    omega
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _t ∈ range I.n, 2*(b+1) := by
      apply sum_le_sum
      intro t _
      apply le_trans _ (L.overlap hd hb t)
      apply card_le_card
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      change (L.cell i).lo = t at he
      exact mem_filter.mpr ⟨hi, he ▸ (L.cell i).lo_at⟩
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, card_range, mul_comm]

/-- The local numerical hypotheses for both error terms and padded
    terms, using the actual leaf and central padding allowances. -/
theorem local_charges (Q : Charges H) (hs : Q.ids ⊆ S)
    (ha : H.Admissible I.l I.n A)
    (hm : ∀ i ∈ Q.ids, Q.moving i ⊆ (L.cell i).Q)
    (hf : ∀ i ∈ Q.ids, Q.fixed i ≤ 1 + 2 * L.pad i)
    (hl : ∀ j, L.Within (Q.group j) j)
    {F : ℝ} (hF : 2 + 96 * (d : ℝ) ≤ F) : Q.Local F I.n := by
  have hsub (j : ℕ) : Q.group j ⊆ Q.ids := filter_subset _ _
  refine ⟨?_, ?_⟩
  · intro j
    have hu := L.units ((hsub j).trans hs) (hl j) ha
    have hp := (L.padding ((hsub j).trans hs)).trans
      (Nat.mul_le_mul_left _ (mass_lt_length ha).le)
    have h₁ : (∑ i ∈ Q.group j, Q.fixed i) ≤ (2 + 96*d) * (j+1) * I.n := by
      calc
        _ ≤ ∑ i ∈ Q.group j, (1 + 2 * L.pad i) :=
          sum_le_sum (fun i hi => hf i (hsub j hi))
        _ = (Q.group j).card + 2 * ∑ i ∈ Q.group j, L.pad i := by
          rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one, ← mul_sum]
        _ ≤ 2*(j+1)*I.n + 2*(48*d*I.n) := Nat.add_le_add hu (Nat.mul_le_mul_left _ hp)
        _ ≤ _ := by
          have h₂ : 48*d*I.n ≤ 48*d*I.n*(j+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h₂) _).trans (le_of_eq (by ring))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF (by positivity : (0:ℝ) ≤ j+1))
        (Nat.cast_nonneg I.n))
    exact_mod_cast h₁
  · intro j x
    exact L.occurrences ((hsub j).trans hs) (hl j) Q.moving
      (fun i hi => hm _ (hsub j hi)) x

end Selection
#print axioms Cells.band_sum
#print axioms Cells.cell_pads
#print axioms Selection.padding
#print axioms Selection.terminal_overlap
#print axioms Selection.occurrences
#print axioms Selection.local_charges
end MaskInduction
