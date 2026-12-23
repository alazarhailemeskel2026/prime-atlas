import MaskBandCritical
import MaskInductionCut

/-!
# The dyadic band rule at a fixed ordinary level

A band is represented by its exponent j, with lower endpoint 2^j.
The active atoms at the level determine its row and upper tail.
The first band contains the K-th largest weight, counting ties.
Whenever a lower row has more atoms than the entire current tail,
maximizing among rows at least that high strictly decreases j and
preserves the rule.

The stopping data refer to actual terminal leaves of a charged
partition. The two alternatives distinguish starting at the top
from descending from the K-th largest band.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction.Band

def row (H : Candidate) (t j : ℕ) :=
  (U H.carrier t).filter fun x => 2^j ≤ H.weight x ∧ H.weight x < 2^(j+1)

def tail (H : Candidate) (t j : ℕ) :=
  (U H.carrier t).filter fun x => 2^j ≤ H.weight x

def count (H : Candidate) (t j : ℕ) := (tail H t j).card

def lightAtoms (H : Candidate) (t d j : ℕ) :=
  (U H.carrier t).filter fun x => d * H.weight x < 2^j

def Light (H : Candidate) (t d : ℕ) (κ : ℝ) (j : ℕ) : Prop :=
  (WeightedPoset.mass H.weight (lightAtoms H t d j) : ℝ) ≤
    κ * (2:ℝ)^j * count H t j

def First (H : Candidate) (t K j : ℕ) : Prop :=
  K ≤ count H t j ∧ (higher H j t).card < K

def Top (H : Candidate) (t k : ℕ) : Prop :=
  Occupied H k (U H.carrier t) ∧ (higher H k t).card = 0

structure Rule (H : Candidate) (t K j : ℕ) : Prop where
  occupied : Occupied H j (U H.carrier t)
  many : K ≤ count H t j
  upper : ∀ y > j, (row H t y).card ≤ max K (row H t j).card

variable {H : Candidate} {t K j k y d i : ℕ} {κ : ℝ}
    {B : Cells H d} {S : Finset ℕ} {R : Selection B S}

structure Stop (R : Selection B S) (p : ℕ → MaskInduction.Factor)
    (c : Scale) (κ : ℝ) (t k i j₀ : ℕ) : Prop where
  mem : i ∈ S
  terminal : (R.choice i).isSome = true
  level : (R.cell i).At t
  first : First H t c.K j₀
  band : R.band i ≤ k
  high : ((2^k:ℕ):ℝ)^(0.96:ℝ) ≤ (2:ℝ)^(R.band i)
  pad : ((2^k:ℕ):ℝ)^(0.95:ℝ) ≤ R.pad i
  bound : R.pad i ≤ (2^k)^2
  loss : Real.logb 2 ((2:ℝ)^j₀ / (2:ℝ)^(R.band i)) ≤
    15 * Real.logb 2 (2 + ((p i).z:ℝ))^2
  cases : (R.band i = k ∧ (higher H (R.band i) t).card = 0 ∧
      count H t (R.band i) < c.K ∧ 2*2^j₀*(p i).z ≤ R.pad i) ∨
    (Rule H t c.K (R.band i) ∧ Light H t d κ (R.band i) ∧
      (Critical c (p i) → (p i).d < 2^(R.band i+1) ∧
        (2^(R.band i) ≤ d*(p i).d ∨ (p i).d*(p i).z^6 < 2^R.band i)))

theorem row_pos :
    0 < (row H t j).card ↔ Occupied H j (U H.carrier t) := by
  rw [card_pos]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,mem_filter.mp hx⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,mem_filter.mpr ⟨hx,h⟩⟩

theorem row_le (H : Candidate) (t j : ℕ) : (row H t j).card ≤ count H t j := by
  apply card_le_card
  intro x hx
  obtain ⟨ha,hx,_⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ha,hx⟩

theorem count_anti (H : Candidate) (t : ℕ) : Antitone (count H t) := by
  intro i j hij
  apply card_le_card
  intro x hx
  obtain ⟨ha,hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ha,(Nat.pow_le_pow_right (by decide) hij).trans hw⟩

theorem count_le_active (H : Candidate) (t j : ℕ) :
    count H t j ≤ (U H.carrier t).card :=
  card_le_card (filter_subset _ _)

theorem top_of_sup (h : (U H.carrier t).Nonempty) :
    Top H t (Nat.log 2 ((U H.carrier t).sup H.weight)) := by
  obtain ⟨x,hx,he⟩ := (U H.carrier t).exists_mem_eq_sup h H.weight
  rw [he]
  refine ⟨⟨x,hx,Nat.pow_log_le_self _ (H.positive x).ne',
    Nat.lt_pow_succ_log_self (by decide) _⟩, ?_⟩
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy,hle⟩ := mem_filter.mp hy
  have hu : H.weight y ≤ H.weight x := he ▸ Finset.le_sup (f := H.weight) hy
  exact (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) _).not_ge (hle.trans hu)

theorem Top.maximal (h : Top H t k) (ho : Occupied H j (U H.carrier t)) :
    j ≤ k := by
  by_contra! hlt
  have hp := (row_pos.mpr ho).trans_le (row_le H t j)
  have hl : count H t j ≤ (higher H k t).card := count_anti H t hlt
  exact (hp.trans_le hl).ne' h.2

theorem first_exists (hK : 0 < K) (ha : K ≤ (U H.carrier t).card) :
    ∃ j, First H t K j := by
  let m := (U H.carrier t).sup H.weight
  let V := (range (m+1)).filter fun j => K ≤ count H t j
  have hv (j : ℕ) (h : K ≤ count H t j) : j ∈ V := by
    obtain ⟨x,hx⟩ := card_pos.mp (hK.trans_le h)
    obtain ⟨hx,hw⟩ := mem_filter.mp hx
    have hle : 2^j ≤ m := hw.trans (Finset.le_sup hx)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.lt_two_pow_self.le.trans hle)),h⟩
  have he : tail H t 0 = U H.carrier t := by
    apply filter_true_of_mem
    intro x _
    simpa only [pow_zero] using (show 1 ≤ H.weight x from H.positive x)
  have hz : K ≤ count H t 0 := by rwa [count,he]
  have hn : V.Nonempty := ⟨0,hv 0 hz⟩
  refine ⟨V.max' hn, (mem_filter.mp (V.max'_mem hn)).2, ?_⟩
  by_contra! h
  exact (Nat.lt_succ_self _).not_ge (V.le_max' _ (hv ((V.max' hn)+1) h))

theorem First.rule (h : First H t K j) : Rule H t K j := by
  refine ⟨?_,h.1,?_⟩
  · by_contra ho
    have hle : count H t j ≤ (higher H j t).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx,hw⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,le_of_not_gt (fun hu => ho ⟨x,hx,hw,hu⟩)⟩
    exact h.2.not_ge (h.1.trans hle)
  intro y hy
  have hle : count H t y ≤ (higher H j t).card := count_anti H t hy
  exact (row_le _ _ _).trans (hle.trans (h.2.le.trans (le_max_left _ _)))

theorem Rule.higher (h : Rule H t K j) (hy : j ≤ y) :
    (row H t y).card ≤ count H t j := by
  rcases hy.eq_or_lt with he | hlt
  · rw [he]
    exact row_le _ _ _
  exact (h.upper _ hlt).trans (max_le h.many (row_le _ _ _))

/-- Maximize the row count on [y,j]. The old upper bound takes
care of every band beyond j. -/
theorem Rule.descend (h : Rule H t K j)
    (hy : count H t j < (row H t y).card) :
    ∃ l, y ≤ l ∧ l < j ∧ Rule H t K l ∧ (row H t y).card ≤ count H t l := by
  have hlt : y < j := lt_of_not_ge fun hle => hy.not_ge (h.higher hle)
  obtain ⟨l,hl,hm⟩ := (Icc y j).exists_max_image (fun n => (row H t n).card)
    ⟨y,mem_Icc.mpr ⟨le_rfl,hlt.le⟩⟩
  have hy' := hm y (mem_Icc.mpr ⟨le_rfl,hlt.le⟩)
  have hbig : count H t j < (row H t l).card := hy.trans_le hy'
  have hlj : l < j := lt_of_not_ge fun hle => hbig.not_ge (h.higher hle)
  refine ⟨l,(mem_Icc.mp hl).1,hlj,⟨row_pos.mp (Nat.zero_lt_of_lt hbig),
    h.many.trans (count_anti H t hlj.le),?_⟩,hy'.trans (row_le _ _ _)⟩
  intro n hn
  apply le_trans _ (le_max_right _ _)
  rcases le_total n j with hnj | hjn
  · exact hm n (mem_Icc.mpr ⟨(mem_Icc.mp hl).1.trans hn.le,hnj⟩)
  exact (h.higher hjn).trans hbig.le

#print axioms top_of_sup
#print axioms first_exists
#print axioms Rule.descend
end MaskInduction.Band
