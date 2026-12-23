import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uncentered averages on the integer line

The input is a nonnegative real function on ℤ. We prove the weak estimate
for any finite collection of centers with witnesses in an arbitrary finite
set. This version permits both a local and a stationary application in §6.1.
We also deduce the usual finite-support form for the unrestricted supremum.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

/-- Mean over an integer interval, including both ends. -/
def average (H : ℤ → ℝ) (a b : ℤ) : ℝ :=
  (∑ i ∈ Icc a b, H i) / (Icc a b).card

/-- The uncentered maximal function. When using its majorant property we
supply boundedness of the averages, either directly or via stationarity. -/
def maximal (H : ℤ → ℝ) (x : ℤ) : ℝ :=
  sSup {v | ∃ a b : ℤ, x ∈ Icc a b ∧ v = average H a b}

/-- Extend a nonempty interval by its own cardinality on each side. -/
def triple (a b : ℤ) : Finset ℤ :=
  Icc (a - (Icc a b).card) (b + (Icc a b).card)

variable {H : ℤ → ℝ} {t : ℝ} {a b c d x y : ℤ}

theorem card_triple (hab : a ≤ b) : (triple a b).card = 3 * (Icc a b).card := by
  simp only [triple, Int.card_Icc]
  omega

theorem subset_triple (a b : ℤ) : Icc a b ⊆ triple a b :=
  Icc_subset_Icc (by omega) (by omega)

/-- Two intersecting intervals have the shorter inside the longer one's triple. -/
theorem triple_contains (hx : x ∈ Icc c d) (hy : y ∈ Icc c d) (hy' : y ∈ Icc a b)
    (h : (Icc c d).card ≤ (Icc a b).card) : x ∈ triple a b := by
  simp only [triple, mem_Icc, Int.card_Icc] at *
  omega

private theorem card_pos (hx : x ∈ Icc a b) : 0 < ((Icc a b).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr (show (Icc a b).Nonempty from ⟨x, hx⟩)

theorem average_gt (hx : x ∈ Icc a b) :
    t < average H a b ↔ t * (Icc a b).card < ∑ i ∈ Icc a b, H i :=
  lt_div_iff₀ (card_pos hx)

theorem average_le (hx : x ∈ Icc a b) :
    average H a b ≤ t ↔ ∑ i ∈ Icc a b, H i ≤ t * (Icc a b).card :=
  div_le_iff₀ (card_pos hx)

theorem average_bounded (hb : ∀ z, H z ≤ t) (hx : x ∈ Icc a b) :
    average H a b ≤ t := by
  rw [average_le hx]
  exact (sum_le_sum (s := Icc a b) fun i _ => hb i).trans_eq (by simp [mul_comm])

theorem maximal_nonneg (hH : ∀ z, 0 ≤ H z) (x : ℤ) : 0 ≤ maximal H x := by
  apply Real.sSup_nonneg
  rintro _ ⟨a, b, _, rfl⟩
  exact div_nonneg (sum_nonneg fun i _ => hH i) (Nat.cast_nonneg _)

theorem average_le_maximal (hb : BddAbove (Set.range H)) (hx : x ∈ Icc a b) :
    average H a b ≤ maximal H x := by
  apply le_csSup _ (show average H a b ∈ {v | ∃ c d : ℤ, x ∈ Icc c d ∧ v = average H c d}
    from ⟨a, b, hx, rfl⟩)
  obtain ⟨m, hm⟩ := hb
  refine ⟨m, ?_⟩
  rintro _ ⟨c, d, hx', rfl⟩
  exact average_bounded (fun z => hm ⟨z, rfl⟩) hx'

theorem le_maximal (hb : BddAbove (Set.range H)) (x : ℤ) : H x ≤ maximal H x := by
  simpa [average] using
    average_le_maximal hb (show x ∈ Icc x x from mem_Icc.mpr ⟨le_rfl, le_rfl⟩)

theorem witness (h : t < maximal H x) :
    ∃ a b : ℤ, x ∈ Icc a b ∧ t < average H a b := by
  have hn : {v | ∃ a b : ℤ, x ∈ Icc a b ∧ v = average H a b}.Nonempty :=
    ⟨_, x, x, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, rfl⟩
  obtain ⟨_, ⟨a, b, hx, rfl⟩, hw⟩ := exists_lt_of_lt_csSup hn h
  exact ⟨a, b, hx, hw⟩

/-- Greedy interval covering. Remove the triple of a longest witness from
the centers and the witness itself from the available mass. -/
theorem weak_boxes (hH : ∀ z, 0 ≤ H z) (ht : 0 ≤ t)
    (S D : Finset ℤ)
    (hw : ∀ x ∈ S, ∃ a b : ℤ, x ∈ Icc a b ∧ Icc a b ⊆ D ∧ t < average H a b) :
    t * S.card ≤ 3 * ∑ x ∈ D, H x := by
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa using mul_nonneg (show (0:ℝ) ≤ 3 by norm_num)
        (sum_nonneg (s := D) (f := H) (fun i _ => hH i))
    have sel : ∀ x, ∃ p : ℤ × ℤ, x ∈ S →
        x ∈ Icc p.1 p.2 ∧ Icc p.1 p.2 ⊆ D ∧ t < average H p.1 p.2 := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨a, b, ha⟩ := hw x hx
        exact ⟨(a,b), fun _ => ha⟩
      · exact ⟨(0,0), fun h => (hx h).elim⟩
    let p := fun x => Classical.choose (sel x)
    have hp := fun x => Classical.choose_spec (sel x)
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image
      (fun x => (Icc (p x).1 (p x).2).card) hs
    let a := (p x).1
    let b := (p x).2
    have hx' : x ∈ Icc a b := (hp x hx).1
    have hsub : Icc a b ⊆ D := (hp x hx).2.1
    have ha : t * (Icc a b).card < ∑ i ∈ Icc a b, H i :=
      (average_gt hx').mp (hp x hx).2.2
    have hab := (mem_Icc.mp hx').1.trans (mem_Icc.mp hx').2
    have hlt : S \ triple a b ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (subset_triple a b hx')
    have hrest := ih (S \ triple a b) hlt (D \ Icc a b) (by
      intro y hy
      obtain ⟨hyS, hyT⟩ := mem_sdiff.mp hy
      obtain ⟨hyw, hyD, hya⟩ := hp y hyS
      refine ⟨(p y).1, (p y).2, hyw, ?_, hya⟩
      intro z hz
      exact mem_sdiff.mpr ⟨hyD hz, fun hi =>
        hyT (triple_contains hyw hz hi (hmax y hyS))⟩)
    have hc : ((S ∩ triple a b).card : ℝ) ≤ 3 * (Icc a b).card := by
      exact_mod_cast (card_le_card (show S ∩ triple a b ⊆ triple a b from inter_subset_right)).trans_eq
        (card_triple hab)
    have hs' : ((S \ triple a b).card : ℝ) + (S ∩ triple a b).card = S.card := by
      exact_mod_cast card_sdiff_add_card_inter S (triple a b)
    rw [← hs', mul_add, ← sum_sdiff hsub, mul_add]
    exact add_le_add hrest ((mul_le_mul_of_nonneg_left hc ht).trans (by linarith))

/-- Finitely supported version of the uncentered weak bound. -/
theorem weak (hH : ∀ z, 0 ≤ H z) (ht : 0 < t)
    (D : Finset ℤ) (hD : ∀ x ∉ D, H x = 0) :
    ∃ S : Finset ℤ, (∀ x, x ∈ S ↔ t < maximal H x) ∧
       t * S.card ≤ 3 * ∑ x ∈ D, H x := by
  let E := {x | t < maximal H x}
  have hle (S : Finset ℤ) (hS : (S : Set ℤ) ⊆ E) :
      t * S.card ≤ 3 * ∑ x ∈ D, H x := by
    have sel : ∀ x, ∃ p : ℤ × ℤ, x ∈ S →
        x ∈ Icc p.1 p.2 ∧ t < average H p.1 p.2 := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨a, b, ha⟩ := witness (hS hx)
        exact ⟨(a,b), fun _ => ha⟩
      · exact ⟨(0,0), fun h => (hx h).elim⟩
    let W := fun x => Icc (Classical.choose (sel x)).1 (Classical.choose (sel x)).2
    have sub : D ⊆ D ∪ S.biUnion W := subset_union_left
    have he : ∑ x ∈ D, H x = ∑ x ∈ D ∪ S.biUnion W, H x :=
      sum_subset sub (fun x _ hn => hD x hn)
    rw [he]
    apply weak_boxes hH ht.le
    intro x hx
    obtain ⟨hw, ha⟩ := Classical.choose_spec (sel x) hx
    refine ⟨_, _, hw, ?_, ha⟩
    exact fun i hi => mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x, hx, hi⟩))
  have he : E.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (3 * (∑ x ∈ D, H x) / t)
    obtain ⟨S, hS, hs⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have h := hle S hS
    rw [hs, mul_comm] at h
    exact (not_lt_of_ge h) ((div_lt_iff₀ ht).mp hn)
  exact ⟨he.toFinset, fun _ => he.mem_toFinset, hle _ (fun _ hx => he.mem_toFinset.mp hx)⟩

#print axioms weak_boxes
#print axioms weak

end PilotRegular
