import CubicLabelResidues
import CubicLabelGap

/-!
# Weighted three-site estimate in bits

This is the exponential version of the CRT estimate. It isolates the
input from the matrix-class argument as the per-residue bound
`2^(-B + err) / period`. The output accounts for the exact sum of
the stage frequency costs in base two, with explicit overhead for
the three positions. Neither the start distribution nor the labels
are required to be independent across stages.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

open Finset Real

variable {ι α : Type*} [Fintype ι] {Q : ι → ℕ} {d i j k L : ℕ}

lemma divisor_level {q : ℕ} (hq : Valid q) (d : ℕ) : level q d ∈ q.divisors :=
  Nat.mem_divisors.mpr ⟨level_dvd q d, hq.sq.ne_zero⟩

lemma totalCost_pos (hq : ∀ x, Valid (Q x)) (d : ℕ) :
    0 < totalCost Q (fun x => mesh (Q x)) d :=
  prod_pos fun x _ => mass_pos (mesh_pos _) (divisor_level (hq x) d)

theorem log_totalCost (hq : ∀ x, Valid (Q x)) (d : ℕ) :
    logb 2 (totalCost Q (fun x => mesh (Q x)) d) =
      ∑ x, logMass (Q x) (level (Q x) d) := by
  unfold totalCost logMass
  rw [Nat.cast_prod]
  exact logb_prod _ _ fun x _ =>
    by exact_mod_cast (mass_pos (mesh_pos _) (divisor_level (hq x) d)).ne'

lemma loss3_log (L : ℕ) : logb 2 (loss3 L) = 1 + 18 * logb 2 ((L : ℝ) + 1) := by
  unfold loss3 radius
  push_cast
  rw [logb_mul (by norm_num) (by positivity), logb_pow, logb_pow,
    logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num
  ring

theorem three_mass_bits (hq : ∀ x, Valid (Q x))
    (hc : Pairwise (fun x y => (Q x).Coprime (Q y)))
    (hd : 0 < d) (h : i < j) (h' : j < k) (hL : k < L)
    (E : Finset α) (start : α → ℕ) (weight : α → ℝ)
    (hs : ∀ x, ∀ u ∈ E, ∀ v ∈ E,
      sample3 (Q x) (mesh (Q x)) i j k (start u) d =
      sample3 (Q x) (mesh (Q x)) i j k (start v) d)
    (B err : ℝ)
    (matrix : ∀ r < period Q,
      (∑ u ∈ E with start u % period Q = r, weight u) ≤ (2 : ℝ) ^ (-B + err) / period Q) :
    (∑ u ∈ E, weight u) ≤ (2 : ℝ) ^
      (-B - (∑ x, logMass (Q x) (level (Q x) d)) + err +
        Fintype.card ι * (1 + 18 * logb 2 ((L : ℝ) + 1))) := by
  have hp := three_mass (fun x => (hq x).sq) (fun x => (hq x).coprime) hc hd
    (fun x => mesh_pos (Q x)) h h' hL E start weight hs ((2 : ℝ) ^ (-B + err))
    (by positivity) matrix
  have hmass : (0 : ℝ) < totalCost Q (fun x => mesh (Q x)) d := by
    exact_mod_cast totalCost_pos hq d
  have hl : (0 : ℝ) < loss3 L := by unfold loss3 radius; positivity
  apply ((le_div_iff₀ hmass).mpr hp).trans
  apply le_of_eq
  symm
  apply (logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity)).mp
  rw [logb_div (by positivity) hmass.ne', logb_mul (by positivity) (by positivity),
    logb_pow, loss3_log, log_totalCost hq, logb_rpow (by norm_num) (by norm_num)]
  ring

#print axioms three_mass_bits

end Erdos1183.CubicLabel
