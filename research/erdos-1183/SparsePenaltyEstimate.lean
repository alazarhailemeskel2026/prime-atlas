import SparsePenaltyPacking
import SparsePenaltyShifts

/-!
# Finite deterministic induction step for sparse sampling

The hypothesis bounds smaller translated copies on carrier windows,
uniformly over the enlarged masks. The conclusion estimates the number
of ideals by explicit terms for discarded levels, penalties, linear
errors and short runs. The hypotheses here do not assert that the
smaller-scale tests or numerical parameter inequalities hold.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel WeightedDeletion LevelProduct
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]
variable {A S : Finset ℤ} {s : ℤ} {a : P → ℕ} {θ δ : ℝ} {k : ℕ}

/-- The bound used when the original penalty is small. -/
theorem by_levels (ha : ∀ x, 0 < a x) (hf : Fits A s a) (hθ : 1 ≤ θ) :
    ((ideals P).card : ℝ) ≤ (penalty A s a θ + 1) * D P := by
  have he : (ideals P).card =
      ∑ t ∈ range (Fintype.card P + 1), (level P t).card :=
    card_eq_sum_card_fiberwise (f := Finset.card) (fun I _ => mem_range.mpr
      (Nat.lt_succ_of_le I.card_le_univ))
  have h : (ideals P).card ≤ (Fintype.card P + 1) * D P := by
    rw [he]
    have h₁ (t : ℕ) (ht : t ∈ range (Fintype.card P + 1)) : (level P t).card ≤ D P := by
      have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
      exact (level_card_le ht').trans (active_le_D ht')
    exact (sum_le_sum h₁).trans (by rw [sum_const, card_range, smul_eq_mul])
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add (penalty_lower ha hf hθ) le_rfl) (Nat.cast_nonneg _)

/-- Bounds for a lower-scale penalized model on an actual carrier window.
The application takes μ to be an upper bound for C cᵣ on this range and
ε to be an upper bound for 2C r^(-0.1). -/
def Smaller (A S : Finset ℤ) (Y : Set ℤ) (R U μ ε ρ : ℝ) (fee cap : ℕ → ℝ) : Prop :=
  ∀ l ∈ A, ∀ r ∈ A, l ≤ r →
    let B := window A l r
    R ≤ (B.card : ℝ) → (B.card : ℝ) ≤ U →
    ∀ T ⊆ sums S (differences A), (0 : ℤ) ∈ T →
    ∀ (Q : Type) [PartialOrder Q] [Fintype Q] (b : Q → ℕ) (v : ℤ),
      (∀ x, 0 < b x) → Fits B v b → (width (ideals Q) : ℝ) ≤ cap B.card →
      (∀ I ∈ ideals Q, ∀ t ∈ T, rank v b I + t ∈ Y) →
      ((ideals Q).card : ℝ) ≤
        μ * ρ ^ (T.card - 1) * penalty B v b (fee B.card) + ε * B.card

namespace Plan

variable (p : Plan A s a θ δ k)
variable {Y : Set ℤ} {R U μ ε ρ T : ℝ} {fee cap : ℕ → ℝ}

/-- Assumptions on the induction range and the smaller carrier tests.
The width control only needs to cover copies in the long range. -/
structure Step (p : Plan A s a θ δ k) (S : Finset ℤ) (Y : Set ℤ)
    (R U μ ε ρ T : ℝ) (fee cap : ℕ → ℝ) : Prop where
  zero : (0 : ℤ) ∈ S
  tests : ∀ I ∈ ideals P, ∀ t ∈ S, rank s a I + t ∈ Y
  main : 0 ≤ μ
  error : 0 ≤ ε
  rho : 0 ≤ ρ
  discount : 2 * ρ ≤ 1
  short : 0 ≤ R
  upper : 1 + ((k : ℝ) + ↑(2 * D P)) * δ ≤ U
  price : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ U → 0 ≤ fee n ∧ fee n ≤ T
  width : ∀ n : ℕ, R ≤ (n : ℝ) → (n : ℝ) ≤ U → (D P : ℝ) ≤ cap n
  smaller : Smaller A S Y R U μ ε ρ fee cap

namespace Step

variable {p} (h : p.Step S Y R U μ ε ρ T fee cap) {u : Run P}
include h

theorem fee_bounds (hu : u ∈ p.runs) :
    0 ≤ fee (u.sites A s a).card ∧ fee (u.sites A s a).card ≤ T :=
  h.price _ ((p.traced hu).sites_pos p.fits) ((p.sites_le hu).trans h.upper)

/-- Apply the uniform smaller-window estimate to the translated copy. -/
theorem long_copy (hu : u ∈ p.runs) (hr : R ≤ ((u.sites A s a).card : ℝ)) :
    (J u.moving : ℝ) ≤
      μ * ρ ^ ((u.mask S a).card - 1) * u.runPenalty A s a (fee (u.sites A s a).card) +
        ε * (u.sites A s a).card := by
  have hv := p.traced hu
  have hu' := (p.sites_le hu).trans h.upper
  have hw := (Nat.cast_le.mpr (Run.width_bound_run u)).trans (h.width _ hr hu')
  exact h.smaller _ (p.fits _ hv.lower_ideal) _ (p.fits _ hv.upper_ideal)
    (rank_mono s a hv.lower_upper) hr hu' _ (hv.mask_subset p.fits S)
    (hv.mask_contains a S h.zero) u.moving (u.weights a) (rank s a u.lower)
    (fun x => p.positive x.val) (hv.fits p.fits) hw (hv.mask_tests h.tests)

theorem per_run (hu : u ∈ p.runs) :
    ((J u.parent.H : ℝ) * J u.moving) ≤
      μ * ρ ^ (S.card - 1) * u.runPenalty A s a (fee (u.sites A s a).card) +
      D P * ε * (u.sites A s a).card + (D P : ℝ)^2 * R := by
  have hprice : 0 ≤ u.runPenalty A s a (fee (u.sites A s a).card) :=
    penalty_nonneg _ _ _ (h.fee_bounds hu).1
  have hmain := mul_nonneg h.main (pow_nonneg h.rho (S.card - 1))
  have herr := mul_nonneg (Nat.cast_nonneg (α := ℝ) (D P)) h.error
  by_cases hr : R ≤ ((u.sites A s a).card : ℝ)
  · have hd := u.factor_bound (show S.Nonempty from ⟨_, h.zero⟩) p.positive h.rho h.discount
    have hb := mul_le_mul_of_nonneg_left (h.long_copy hu hr)
      (Nat.cast_nonneg (α := ℝ) (J u.parent.H))
    refine hb.trans (le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h.short)))
    rw [mul_add]
    apply add_le_add
    · rw [← mul_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd h.main) hprice
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr u.parent.H_count_le_D) h.error) (Nat.cast_nonneg _)
  · have hsmall := Nat.cast_le (α := ℝ) |>.mpr (p.rank_bound hu)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at hsmall
    exact hsmall.trans ((mul_le_mul_of_nonneg_left (le_of_not_ge hr) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (add_nonneg (mul_nonneg hmain hprice)
        (mul_nonneg herr (Nat.cast_nonneg _)))))

/-- Final finite estimate, before choosing powers of the ambient length. -/
theorem estimate :
    ((ideals P).card : ℝ) ≤ p.waste.card +
      (μ * ρ ^ (S.card - 1) * ((p.span : ℝ) + p.runs.card * (T * ↑(2 * D P))) +
       D P * ε * ((p.runs.card : ℝ) + 2 * (D P : ℝ)^3 * p.span) +
       p.runs.card * ((D P : ℝ)^2 * R)) := by
  have hsum := sum_le_sum (s := p.runs) (fun _ hu => h.per_run hu)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hc := Nat.cast_le (α := ℝ) |>.mpr p.count
  rw [Nat.cast_add, Nat.cast_sum] at hc
  simp only [Nat.cast_mul] at hc
  have hs := Nat.cast_le (α := ℝ) |>.mpr p.sites_total
  rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hs
  have hpen := p.penalty_total (fun u => fee (u.sites A s a).card)
    (fun _ hu => h.fee_bounds hu)
  exact hc.trans (add_le_add le_rfl (hsum.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hpen (mul_nonneg h.main (pow_nonneg h.rho _)))
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg _) h.error))) le_rfl)))

end Step
end Plan

#print axioms by_levels
#print axioms Plan.Step.long_copy
#print axioms Plan.Step.per_run
#print axioms Plan.Step.estimate
end SparsePenalty
