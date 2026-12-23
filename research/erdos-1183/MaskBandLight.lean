import MaskBandRows
import MaskBandPotential
import Mathlib.Data.Real.Sqrt

/-!
# A failed light test gives a descending band move

Group the light atoms by the dyadic band of their weight. A geometric
sum of square roots bounds their total mass unless a band has at least
100 times the current upper-tail count, times the square root of the
ratio of the two scales. The explicit condition 800 ≤ κ √d works for
any integer reciprocal d of the relative cutoff, including dyadic d.

After maximizing the row count above that band, the new tail grows
by a factor at least 100 and the loss is at most twice the increase
of its logarithm.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel
open scoped Classical
noncomputable section

namespace MaskInduction.Band

variable {H : Candidate} {t d j y k K m n l : ℕ} {κ : ℝ}

def root (j : ℕ) := Real.sqrt ((2:ℝ)^j)

theorem root_pos (j : ℕ) : 0 < root j := Real.sqrt_pos.mpr (by positivity)

theorem root_mono : Monotone root :=
  fun _ _ h => Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) h)

theorem root_sq (j : ℕ) : root j ^ 2 = (2:ℝ)^j := Real.sq_sqrt (by positivity)

theorem root_sum (n : ℕ) : (∑ y ∈ range (n+1), root y) ≤ 4 * root n := by
  induction n with
  | zero => rw [Nat.zero_add, sum_range_one]; linarith only [root_pos 0]
  | succ n ih =>
    have he : root (n+1) = root n * Real.sqrt 2 := by
      rw [root, root, pow_succ, Real.sqrt_mul (by positivity)]
    have hs : 4/3 ≤ Real.sqrt 2 := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    have hm := mul_le_mul_of_nonneg_left hs (root_pos n).le
    rw [sum_range_succ,he]
    linarith only [ih,hm]

theorem root_sum_cut (Y : Finset ℕ) (hy : ∀ y ∈ Y, d * 2^y < 2^j) :
    Real.sqrt d * (∑ y ∈ Y, root y) ≤ 4 * root j := by
  rcases Y.eq_empty_or_nonempty with he | he
  · rw [he,sum_empty,mul_zero]
    exact mul_nonneg (by norm_num) (root_pos _).le
  let a := Y.max' he
  have hs : Y ⊆ range (a+1) := fun y h =>
    mem_range.mpr (Nat.lt_succ_of_le (Y.le_max' y h))
  have hb : Real.sqrt d * root a ≤ root j := by
    rw [root,root,← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (hy a (Y.max'_mem he)).le)
  have hm := (sum_le_sum_of_subset_of_nonneg hs
    (fun y _ _ => (root_pos y).le)).trans (root_sum a)
  refine (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)).trans ?_
  linarith only [hb]

def lightRows (H : Candidate) (t d j : ℕ) :=
  (lightAtoms H t d j).image fun x => Nat.log 2 (H.weight x)

theorem light_rows_cut (hy : y ∈ lightRows H t d j) : d * 2^y < 2^j := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact lt_of_le_of_lt (Nat.mul_le_mul_left d
    (Nat.pow_log_le_self _ (H.positive x).ne')) (mem_filter.mp hx).2

theorem light_mass_le (H : Candidate) (t d j : ℕ) :
    WeightedPoset.mass H.weight (lightAtoms H t d j) ≤
      ∑ y ∈ lightRows H t d j, (row H t y).card * 2^(y+1) := by
  let f := fun x => Nat.log 2 (H.weight x)
  have hm : ∀ x ∈ lightAtoms H t d j, f x ∈ lightRows H t d j :=
    fun _ hx => mem_image_of_mem f hx
  rw [WeightedPoset.mass, ← sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro y _
  let V := (lightAtoms H t d j).filter fun x => f x = y
  have hs : V ⊆ row H t y := by
    intro x hx
    obtain ⟨ha,hy⟩ := mem_filter.mp hx
    rw [← hy]
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,Nat.pow_log_le_self _ (H.positive x).ne',
      Nat.lt_pow_succ_log_self (by decide) _⟩
  calc
    _ ≤ ∑ _x ∈ V, 2^(y+1) := sum_le_sum fun x hx => (mem_filter.mp (hs hx)).2.2.le
    _ ≤ _ := by
      rw [sum_const,Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card hs)

/-- The square-root inequality is written without division. -/
theorem dense_row (hd : 1 ≤ d) (hcut : 800 ≤ κ * Real.sqrt d)
    (hl : ¬ Light H t d κ j) :
    ∃ y ∈ lightRows H t d j,
      100 * (count H t j : ℝ) * root j ≤ ((row H t y).card:ℝ) * root y := by
  by_contra! h
  let Y := lightRows H t d j
  let m := (count H t j : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hp := root_pos j
  have hs : (WeightedPoset.mass H.weight (lightAtoms H t d j) : ℝ) ≤
      200 * m * root j * ∑ y ∈ Y, root y := by
    have hn := (Nat.cast_le (α := ℝ)).mpr (light_mass_le H t d j)
    rw [Nat.cast_sum] at hn
    refine hn.trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    have hr := mul_le_mul_of_nonneg_right (h y hy).le (root_pos y).le
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,← root_sq]
    unfold m
    linarith only [hr]
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hg := root_sum_cut (d := d) (j := j) Y (fun _ hy => light_rows_cut hy)
  apply hl
  unfold Light
  apply le_of_mul_le_mul_left _ hsqrt
  calc
    _ ≤ Real.sqrt d * (200 * m * root j * ∑ y ∈ Y, root y) :=
      mul_le_mul_of_nonneg_left hs hsqrt.le
    _ = 200 * m * root j * (Real.sqrt d * ∑ y ∈ Y, root y) := by ring
    _ ≤ 200 * m * root j * (4 * root j) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 800 * ((2:ℝ)^j * m) := by rw [← root_sq]; ring
    _ ≤ κ * Real.sqrt d * ((2:ℝ)^j * m) :=
      mul_le_mul_of_nonneg_right hcut (by positivity)
    _ = _ := by unfold m; ring

theorem log_root (j : ℕ) : 2 * Real.logb 2 (root j) = j := by
  have he := congrArg (Real.logb 2) (root_sq j)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),
    mul_one,Nat.cast_ofNat] at he
  exact he

theorem root_cost (hm : 0 < m) (hn : 0 < n)
    (h : (m:ℝ)*root j ≤ (n:ℝ)*root l) :
    (j:ℝ) - l ≤ 2 * (lg n - lg m) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (mul_pos hm' (root_pos j)) h
  rw [Real.logb_mul hm'.ne' (root_pos j).ne',Real.logb_mul hn'.ne' (root_pos l).ne'] at hh
  unfold lg
  linarith only [hh,log_root j,log_root l]

theorem Rule.pos (h : Rule H t K j) : 0 < count H t j :=
  (row_pos.mpr h.occupied).trans_le (row_le _ _ _)

theorem Rule.light_move (h : Rule H t K j) (hd : 1 ≤ d)
    (hcut : 800 ≤ κ * Real.sqrt d) (hl : ¬ Light H t d κ j) :
    ∃ l, l < j ∧ Rule H t K l ∧ 100 * count H t j ≤ count H t l ∧
      (j:ℝ) - l ≤ 2 * (lg (count H t l) - lg (count H t j)) := by
  obtain ⟨y,hy,hdense⟩ := dense_row hd hcut hl
  have hlt : y ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ hd).trans (light_rows_cut hy).le)
  have hrow : 100 * count H t j ≤ (row H t y).card := by
    have he : 100 * (count H t j:ℝ) ≤ ((row H t y).card:ℝ) :=
      le_of_mul_le_mul_right (hdense.trans
        (mul_le_mul_of_nonneg_left (root_mono hlt) (Nat.cast_nonneg _))) (root_pos j)
    exact_mod_cast he
  have hp := h.pos
  obtain ⟨l,hyl,hlj,hr,hm⟩ := h.descend (show count H t j < (row H t y).card by omega)
  refine ⟨l,hlj,hr,hrow.trans hm,root_cost h.pos hr.pos ?_⟩
  have h₁ : (count H t j:ℝ) ≤ 100 * (count H t j:ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h₁ (root_pos j).le).trans
    (hdense.trans (mul_le_mul (Nat.cast_le.mpr hm) (root_mono hyl)
      (root_pos _).le (Nat.cast_nonneg _)))

#print axioms root_sum_cut
#print axioms dense_row
#print axioms Rule.light_move
end MaskInduction.Band
