import PilotTransferLaw

/-!
# Elementary moment bound for arbitrary dyadic penalties

An event at index j incurs the cost 2^(1000j). The largest active
scale controls the sum. This gives a uniform moment estimate for the
finite pilot weights without any assumptions about dependence.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open PilotTransfer

theorem sum_geometric (n p : ℕ) (hp : 1 ≤ p) :
    1 + ∑ j ∈ range n, (2:ℝ) ^ (p*j) ≤ 2 ^ (p*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, Nat.mul_succ, pow_add]
    have h2 : (2 : ℝ) ≤ 2 ^ p := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hp
    linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (p*n))]

/-- The largest active dyadic term controls the whole sum. -/
theorem layer_power (D : Finset ℕ) (m : ℕ) :
    (1 + ∑ j ∈ D, (2:ℝ) ^ (1000*j)) ^ m ≤
      2 ^ m * (1 + ∑ j ∈ D, (2:ℝ) ^ (1000*m*j)) := by
  rcases D.eq_empty_or_nonempty with hD | hD
  · simp only [hD, sum_empty, add_zero, mul_one, one_pow]
    exact one_le_pow₀ (by norm_num)
  let j := D.max' hD
  have hj : j ∈ D := max'_mem _ _
  have hs : D.erase j ⊆ range j := by
    intro k hk
    obtain ⟨hne, hmem⟩ := mem_erase.mp hk
    exact mem_range.mpr (lt_of_le_of_ne (le_max' _ _ hmem) hne)
  have hp : 1 + ∑ k ∈ D, (2:ℝ) ^ (1000*k) ≤ 2 * 2 ^ (1000*j) := by
    rw [← sum_erase_add D (fun k => (2:ℝ) ^ (1000*k)) hj, ← add_assoc]
    have hle : ∑ k ∈ D.erase j, (2:ℝ) ^ (1000*k) ≤ ∑ k ∈ range j, (2:ℝ) ^ (1000*k) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    linarith [sum_geometric j 1000 (by omega)]
  have hsum : (2:ℝ) ^ (1000*m*j) ≤ ∑ k ∈ D, (2:ℝ) ^ (1000*m*k) :=
    single_le_sum (f := fun k => (2:ℝ) ^ (1000*m*k)) (fun _ _ => by positivity) hj
  calc
    _ ≤ ((2:ℝ) * 2 ^ (1000*j)) ^ m :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (sum_nonneg fun _ _ => by positivity)) hp _
    _ = 2 ^ m * (2:ℝ) ^ (1000*m*j) := by
      rw [mul_pow, ← pow_mul, show 1000*j*m = 1000*m*j by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity)

/-- The finite moment bound under a summable upper estimate for the
rescaled event probabilities. -/
theorem layer_moment {X : Pilot} {m : ℕ} {C : ℝ}
    (S : Finset ℕ) (bad : ℕ → Profile → Prop)
    (ht : ∑ j ∈ S, (2:ℝ) ^ (1000*m*j) * X.prob (bad j) ≤ C) :
    X.expect (fun P => (1 + ∑ j ∈ S, if bad j P then (2:ℝ) ^ (1000*j) else 0) ^ m) ≤
      2 ^ m * (1 + C) := by
  let A : ℕ → Profile → ℝ :=
    fun j P => (2:ℝ) ^ (1000*m*j) * (if bad j P then 1 else 0)
  have hs : ∑ j ∈ S, X.expect (A j) ≤ C := by
    apply le_trans _ ht
    exact sum_le_sum fun j _ => (Pilot.expect_const_mul X _
      (fun P => if bad j P then 1 else 0)).le
  calc
    _ ≤ X.expect (fun P => 2 ^ m * (1 + ∑ j ∈ S, A j P)) := by
      apply Pilot.expect_mono
      intro i _
      simpa only [A, mul_ite, mul_one, mul_zero, sum_filter] using
        layer_power (S.filter fun j => bad j (X.profile i)) m
    _ = 2 ^ m * (1 + ∑ j ∈ S, X.expect (A j)) := by
      rw [Pilot.expect_const_mul, Pilot.expect_add, Pilot.expect_const, Pilot.expect_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hs) (by positivity)

#print axioms layer_power
#print axioms layer_moment
end PilotRegular
