import PilotRegularLayers
import Mathlib.Tactic.LinearCombination

/-!
# A regular majorant from the uncentered maximal function

For nonnegative bounded H on ℤ, the average of √(M H) over any nonempty
interval is bounded by six times its value at any point of that interval.
Applied to H = F^(2r), this gives the regularity inequality in §6.1 with
an absolute constant independent of r. We state the estimate both at
each point and as an infimum, for every positive integer r.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

variable {H F : ℤ → ℝ} {a b c d x y : ℤ} {r : ℕ} {t : ℝ}

private theorem mass (hb : BddAbove (Set.range H)) (hy : y ∈ Icc a b) :
    ∑ x ∈ Icc a b, H x ≤ maximal H y * (Icc a b).card :=
  (average_le hy).mp (average_le_maximal hb hy)

/-- An interval at least as long as the target interval and meeting it
has average at most twice the maximal value at any target point. -/
theorem average_large (hH : ∀ z, 0 ≤ H z) (hb : BddAbove (Set.range H))
    (hy : y ∈ Icc a b) (hx : x ∈ Icc a b) (hx' : x ∈ Icc c d)
    (hc : (Icc a b).card ≤ (Icc c d).card) :
    average H c d ≤ 2 * maximal H y := by
  let D := Icc (min a c) (max b d)
  have hy' : y ∈ D := Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) hy
  have sub : Icc c d ⊆ D := Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
  have hs : (D.card : ℝ) ≤ 2 * (Icc c d).card := by
    have hs' : D.card ≤ 2 * (Icc c d).card := by
      dsimp only [D]
      simp only [mem_Icc, Int.card_Icc] at *
      omega
    exact_mod_cast hs'
  apply (average_le hx').mpr
  calc
    _ ≤ ∑ z ∈ D, H z := sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hH z)
    _ ≤ maximal H y * D.card := mass hb hy'
    _ ≤ maximal H y * (2 * (Icc c d).card) :=
      mul_le_mul_of_nonneg_left hs (maximal_nonneg hH y)
    _ = _ := by ring

/-- Local weak estimate with counting measure on the target interval. -/
theorem weak_local (hH : ∀ z, 0 ≤ H z) (hb : BddAbove (Set.range H))
    (hy : y ∈ Icc a b) (ht : 0 < t) :
    t * ((Icc a b).filter (fun x => t < maximal H x)).card ≤
      9 * maximal H y * (Icc a b).card := by
  let S := (Icc a b).filter (fun x => t < maximal H x)
  by_cases hl : t ≤ 2 * maximal H y
  · have h1 : t ≤ 9 * maximal H y := by linarith [maximal_nonneg hH y]
    have h2 : (S.card : ℝ) ≤ (Icc a b).card := by
      exact_mod_cast (card_filter_le (Icc a b) (fun x => t < maximal H x))
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (ht.le.trans h1)
  have hs : ∀ z ∈ S, ∃ c d : ℤ,
      z ∈ Icc c d ∧ Icc c d ⊆ triple a b ∧ t < average H c d := by
    intro z hz
    obtain ⟨hz', hgt⟩ := mem_filter.mp hz
    obtain ⟨c, d, hzc, hA⟩ := witness hgt
    have hcd : (Icc c d).card ≤ (Icc a b).card := by
      by_contra! hlt
      exact hl (hA.le.trans (average_large hH hb hy hz' hzc hlt.le))
    exact ⟨c, d, hzc, (fun _ hu => triple_contains hu hzc hz' hcd), hA⟩
  have hsum : ∑ x ∈ triple a b, H x ≤ maximal H y * (triple a b).card :=
    mass hb (subset_triple a b hy)
  have hab := (mem_Icc.mp hy).1.trans (mem_Icc.mp hy).2
  rw [card_triple hab] at hsum
  push_cast at hsum
  exact (weak_boxes hH ht.le _ _ hs).trans (by linarith)

theorem sqrt_regular (hH : ∀ z, 0 ≤ H z) (hb : BddAbove (Set.range H))
    (hy : y ∈ Icc a b) :
    ∑ x ∈ Icc a b, Real.sqrt (maximal H x) ≤
      6 * Real.sqrt (maximal H y) * (Icc a b).card := by
  have h0 := maximal_nonneg hH y
  have hl := layers (Icc a b) (fun _ => 1) (maximal H)
    (A := 9 * maximal H y * (Icc a b).card) (by positivity)
    (fun _ _ => zero_le_one) (fun z _ => maximal_nonneg hH z) (by
      intro t ht
      simpa using weak_local hH hb hy ht)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hl
  refine hl.trans_eq ?_
  rw [Real.sqrt_mul (by positivity) ((Icc a b).card : ℝ), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9)]
  have eq : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
  rw [eq]
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Icc a b).card)
  linear_combination 6 * Real.sqrt (maximal H y) * hs

/-- The maximal-function weight for a nonnegative input F. -/
def power (F : ℤ → ℝ) (r : ℕ) : ℤ → ℝ := fun i => F i ^ (2*r)

def majorant (F : ℤ → ℝ) (r : ℕ) : ℤ → ℝ :=
  fun i => maximal (power F r) i ^ ((↑(2*r) : ℝ)⁻¹)

theorem power_nonneg (F : ℤ → ℝ) (r : ℕ) (x : ℤ) : 0 ≤ power F r x := by
  rw [power, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem power_bounded (hF : ∀ z, 0 ≤ F z) (hb : BddAbove (Set.range F)) (r : ℕ) :
    BddAbove (Set.range (power F r)) := by
  obtain ⟨m, hm⟩ := hb
  refine ⟨m ^ (2*r), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact pow_le_pow_left₀ (hF x) (hm ⟨x, rfl⟩) _

theorem majorant_nonneg (F : ℤ → ℝ) (r : ℕ) (x : ℤ) : 0 ≤ majorant F r x :=
  Real.rpow_nonneg (maximal_nonneg (power_nonneg F r) x) _

theorem majorant_power (hr : 0 < r) (F : ℤ → ℝ) (x : ℤ) :
    majorant F r x ^ (2*r) = maximal (power F r) x :=
  Real.rpow_inv_natCast_pow (maximal_nonneg (power_nonneg F r) x) (by omega)

theorem majorant_sqrt (hr : 0 < r) (F : ℤ → ℝ) (x : ℤ) :
    majorant F r x ^ r = Real.sqrt (maximal (power F r) x) := by
  rw [← majorant_power hr, Nat.mul_comm 2 r, pow_mul]
  exact (Real.sqrt_sq (pow_nonneg (majorant_nonneg F r x) r)).symm

theorem le_majorant (hr : 0 < r) (hF : ∀ z, 0 ≤ F z)
    (hb : BddAbove (Set.range F)) (x : ℤ) : F x ≤ majorant F r x := by
  apply (pow_le_pow_iff_left₀ (hF x) (majorant_nonneg F r x) (n := 2*r) (by omega)).mp
  rw [majorant_power hr]
  exact le_maximal (power_bounded hF hb r) x

/-- The local estimate with a chosen reference site y. -/
theorem regular_at (hr : 0 < r) (hF : ∀ z, 0 ≤ F z) (hb : BddAbove (Set.range F))
    (hy : y ∈ Icc a b) :
    ∑ x ∈ Icc a b, majorant F r x ^ r ≤
      6 * majorant F r y ^ r * (Icc a b).card := by
  simp_rw [majorant_sqrt hr]
  exact sqrt_regular (power_nonneg F r) (power_bounded hF hb r) hy

/-- The regularity bound of §6.1. The constant 6 works at every
positive integer r, independent of the length and location. -/
theorem regular (hr : 0 < r) (hF : ∀ z, 0 ≤ F z) (hb : BddAbove (Set.range F))
    (hj : (Icc a b).Nonempty) :
    average (fun x => majorant F r x ^ r) a b ≤
      6 * (Icc a b).inf' hj (fun x => majorant F r x ^ r) := by
  obtain ⟨y, hy, he⟩ := exists_min_image (Icc a b) (fun x => majorant F r x ^ r) hj
  apply (average_le hy).mpr
  exact (regular_at hr hF hb hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_inf' hj _ he) (by norm_num)) (Nat.cast_nonneg _))

#print axioms sqrt_regular
#print axioms le_majorant
#print axioms regular_at
#print axioms regular

end PilotRegular
