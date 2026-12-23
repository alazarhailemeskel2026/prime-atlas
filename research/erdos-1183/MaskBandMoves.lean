import MaskBandCells
import MaskBandPotential

/-!
# Decreasing moves from critical factors

At least .988 z active atoms have the chosen longest step D as
their weight. A step in a higher band contradicts the row bound
in the rule. When d D < g and g ≤ D z^6, the class is disjoint
from the whole upper tail. Maximizing above the band of D gives
a strictly lower band with at least eighty times as many atoms
in its tail. The two loss bounds persist across that move.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction.Band

variable {H : Candidate} {t k d i j₀ j l D z : ℕ}
    {B : Cells H d} {S : Finset ℕ} {R : Selection B S}
    {F : MaskInduction.Factor} {c : Scale}

/-- The usual row bound for a set of active atoms of a common weight. -/
theorem in_row {A : Finset H.carrier} (ht : (R.cell i).At t)
    (ha : A ⊆ (R.cell i).H) (hw : ∀ x ∈ A, H.weight x = D) :
    A.card ≤ (row H t (Nat.log 2 D)).card := by
  apply card_le_card
  intro x hx
  rw [← hw x hx]
  exact mem_filter.mpr ⟨Cell.H_active ht (ha hx),Nat.pow_log_le_self _ (H.positive x).ne',
    Nat.lt_pow_succ_log_self (by decide) _⟩

theorem Critical.step_lt (h : Critical c F) (hi : i ∈ S) (ht : (R.cell i).At t)
    (ha : F.H = persistent H (R.cell i).H) (hr : Rule H t c.K (R.band i)) :
    F.d < 2^(R.band i+1) := by
  by_contra! hbig
  obtain ⟨A,hA,hm,hw⟩ := h.class_in ha
  have hj : R.band i < Nat.log 2 F.d := Nat.le_log_of_pow_le (by decide) hbig
  have hu := (in_row ht hA hw).trans (hr.upper _ hj)
  have hrow : row H t (R.band i) ⊆ (R.cell i).H := by
    intro x hx
    obtain ⟨hx,hx',_⟩ := mem_filter.mp hx
    exact tail_in_cell hi ht (mem_filter.mpr ⟨hx,hx'⟩)
  have hd : Disjoint (row H t (R.band i)) A := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact ((mem_filter.mp hx).2.2.trans_le hbig).ne (hw x hx')
  have hc := card_le_card (union_subset hrow hA)
  rw [card_union_of_disjoint hd] at hc
  have hz := (cell_size ha).1
  have hK := c.le_threshold
  have h₀ : 100 * c.threshold < F.z := h.1
  omega

theorem critical_cost (hz : 0 < z) (hle : Nat.log 2 D ≤ l)
    (hspan : 2^j ≤ D * z^6) :
    (j:ℝ) - l ≤ 6 * lg z + 1 := by
  have hd : D ≤ 2^(l+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hle))
  have hi : (2:ℝ)^j ≤ (2:ℝ)^(l+1) * (z:ℝ)^6 := by
    exact_mod_cast hspan.trans (Nat.mul_le_mul_right _ hd)
  have hm := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hi
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hm
  push_cast at hm
  unfold lg
  linarith only [hm]

theorem Critical.move (h : Critical c F) (hi : i ∈ S) (ht : (R.cell i).At t)
    (ha : F.H = persistent H (R.cell i).H) (hr : Rule H t c.K (R.band i))
    (hd : d*F.d < 2^R.band i) (hspan : 2^R.band i ≤ F.d*F.z^6) :
    ∃ l, l < R.band i ∧ Rule H t c.K l ∧
      1000 * count H t (R.band i) ≤ 12 * F.z ∧
      988 * F.z ≤ 1000 * count H t l ∧
      80 * count H t (R.band i) ≤ count H t l ∧
      (R.band i:ℝ) - l ≤ 6 * lg F.z + 1 := by
  obtain ⟨A,hA,hm,hw⟩ := h.class_in ha
  have hD : F.d < 2^R.band i := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ B.positive) hd
  have hdisj : Disjoint (tail H t (R.band i)) A := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact hD.not_ge ((mem_filter.mp hx).2.trans (hw x hx').le)
  have hc := card_le_card (union_subset (tail_in_cell hi ht) hA)
  rw [card_union_of_disjoint hdisj] at hc
  change count H t (R.band i) + A.card ≤ (R.cell i).H.card at hc
  have hz := (cell_size ha).1
  have hz₀ : 0 < F.z := by omega
  have hrow := in_row ht hA hw
  have hbig : count H t (R.band i) < (row H t (Nat.log 2 F.d)).card := by omega
  obtain ⟨l,hyl,hl,hr',hle⟩ := hr.descend hbig
  exact ⟨l,hl,hr',by omega,by omega,by omega,critical_cost hz₀ hyl hspan⟩

theorem Critical.support_cap (h : Critical c F) (ht : (R.cell i).At t)
    (ha : F.H = persistent H (R.cell i).H)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ)) :
    999 * (F.z:ℝ) ≤ 1000 * cap k := by
  have hh : height F.H ≤ cap k := by
    rw [ha]
    exact lg_cap (J_pos (R.cell i).H)
      ((Nat.cast_le.mpr (J_mono (Cell.H_active ht))).trans hs)
  have he : deficit F.H = (F.z:ℝ) - height F.H := rfl
  linarith only [h.2,he,hh]

/-- A move at a critical factor pays both finite potentials. -/
theorem Critical.descend (h : Critical c F) (hi : i ∈ S) (ht : (R.cell i).At t)
    (ha : F.H = persistent H (R.cell i).H) (hr : Rule H t c.K (R.band i))
    (hd : d*F.d < 2^R.band i) (hspan : 2^R.band i ≤ F.d*F.z^6)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hloss : Loss k j₀ (R.band i) (count H t (R.band i))) :
    ∃ l, l < R.band i ∧ Rule H t c.K l ∧ Loss k j₀ l (count H t l) := by
  obtain ⟨l,hl,hr',hb,ha',_,hcost⟩ := h.move hi ht ha hr hd hspan
  exact ⟨l,hl,hr',hloss.critical (c.positive.trans_le hr.many)
    hb ha' (h.support_cap ht ha hs) hcost⟩

#print axioms Critical.step_lt
#print axioms Critical.move
#print axioms Critical.support_cap
#print axioms Critical.descend
end MaskInduction.Band
