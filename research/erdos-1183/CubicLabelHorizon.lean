import CubicLabelModuli
import Mathlib.Data.Nat.Find

/-!
# Scale and horizon of the explicit moduli

The horizon is the maximum stage with product of the cubed moduli at
most `2^(m/100)`. All estimates use base two. Its additive error in
`log m` is less than 19, and the power and mass conclusions in the
paper hold whenever `log m ≥ 4000`. The divisor list is arbitrary.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel.Supply
open Finset Real
noncomputable section

def volume (i : ℕ) : ℝ := ∑ j ∈ Icc 1 i, logb 2 (modulus j)

def keyPeriod (i : ℕ) : ℕ := ∏ j ∈ Icc 1 i, modulus j ^ 3

lemma keyPeriod_pos (i : ℕ) : 0 < keyPeriod i :=
  prod_pos fun j _ => pow_pos (modulus_valid j).pos _

lemma keyPeriod_log (i : ℕ) : logb 2 (keyPeriod i) = 3 * volume i := by
  rw [keyPeriod, Nat.cast_prod, logb_prod _ (fun j => ((modulus j ^ 3 : ℕ) : ℝ))
    (fun j _ => show ((modulus j ^ 3 : ℕ) : ℝ) ≠ 0 by
      exact_mod_cast (pow_pos (modulus_valid j).pos 3).ne'), volume, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_pow, logb_pow]
  norm_num

@[simp] lemma volume_zero : volume 0 = 0 := by simp [volume]

lemma volume_succ (i : ℕ) : volume (i+1) = volume i + logb 2 (modulus (i+1)) := by
  have he : Icc 1 (i + 1) = insert (i + 1) (Icc 1 i) := by
    ext j
    simp only [mem_insert, mem_Icc]
    omega
  unfold volume
  rw [he, sum_insert (by simp), add_comm]

lemma volume_nonneg (i : ℕ) : 0 ≤ volume i := sum_nonneg fun _ _ => log_nonneg_nat _

lemma volume_low {i : ℕ} (h : 0 < i) : (2 : ℝ) ^ i ≤ volume i := by
  exact (modulus_log i).1.trans (single_le_sum (f := fun j => logb 2 (modulus j))
    (fun _ _ => log_nonneg_nat _) (mem_Icc.mpr ⟨h,le_rfl⟩))

lemma modulus_upper {i : ℕ} (hi : 0 < i) :
    logb 2 (modulus i) ≤ (2 : ℝ) ^ i + 384 * i := by
  apply (modulus_log i).2.trans
  have h : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i from hi)
  linarith

lemma volume_high (i : ℕ) : volume i ≤ 770 * (2 : ℝ) ^ i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have h : ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i+1) := by
      exact_mod_cast (show i + 1 ≤ 2 ^ (i+1) from Nat.lt_two_pow_self.le)
    have hu := modulus_upper (Nat.succ_pos i)
    rw [volume_succ, pow_succ]
    rw [pow_succ] at h hu
    linarith

lemma volume_next {i : ℕ} (hi : 16 ≤ i) : volume (i+1) ≤ 3 * volume i := by
  have hl : 3 * (2 : ℝ) ^ i ≤ 2 * volume i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hv := volume_low (i := j) (by omega)
    have hm := (modulus_log (j+1)).1
    rw [pow_succ] at hm
    rw [volume_succ, pow_succ]
    linarith
  have hs : (768 : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i+1) := by
    exact_mod_cast grows_linearly 768 16 (by decide) (by decide) (i+1) (by omega)
  have hm := modulus_upper (Nat.succ_pos i)
  rw [pow_succ] at hs hm
  rw [volume_succ]
  linarith

def fits (m i : ℕ) : Prop := 300 * volume i ≤ m

def horizon (m : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fits m) m

lemma fits_iff (m i : ℕ) :
    fits m i ↔ (keyPeriod i : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 100) := by
  have hv : (0 : ℝ) < keyPeriod i := by exact_mod_cast keyPeriod_pos i
  rw [← logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hv, keyPeriod_log, fits]
  constructor <;> intro h <;> linarith

lemma horizon_fits (m : ℕ) : fits m (horizon m) := by
  classical
  exact Nat.findGreatest_spec (P := fits m) (Nat.zero_le m) (by simp [fits])

lemma horizon_max {m i : ℕ} (h : fits m i) : i ≤ horizon m := by
  classical
  have hl : i ≤ m := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Nat.zero_le _
    have hpow : (i : ℝ) ≤ 2 ^ i := by exact_mod_cast (show i ≤ 2 ^ i from Nat.lt_two_pow_self.le)
    unfold fits at h
    have := volume_low hi
    have : (i : ℝ) ≤ m := by linarith [volume_nonneg i]
    exact_mod_cast this
  exact Nat.le_findGreatest hl h

theorem greatest_horizon (m : ℕ) :
    (keyPeriod (horizon m) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 100) ∧
    ∀ i : ℕ, (keyPeriod i : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 100) → i ≤ horizon m :=
  ⟨(fits_iff m _).mp (horizon_fits m), fun i h => horizon_max ((fits_iff m i).mpr h)⟩

lemma horizon_crossing (m : ℕ) : (m : ℝ) < 300 * volume (horizon m + 1) := by
  by_contra! h
  exact Nat.not_succ_le_self _ (horizon_max (m := m) (i := horizon m + 1) h)

theorem horizon_size {m : ℕ} (hm : 0 < m) :
    (2 : ℝ) ^ horizon m ≤ m ∧ logb 2 m - 19 < horizon m ∧ (horizon m : ℝ) ≤ logb 2 m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlow : (2 : ℝ) ^ horizon m ≤ m := by
    rcases Nat.eq_zero_or_pos (horizon m) with h | h
    · rw [h, pow_zero]
      exact_mod_cast (show 1 ≤ m from hm)
    · have hh := horizon_fits m
      unfold fits at hh
      linarith [volume_low h, volume_nonneg (horizon m)]
  have hhigh : (m : ℝ) < 2 ^ (horizon m + 19) := by
    have hc := horizon_crossing m
    have hu := volume_high (horizon m + 1)
    rw [pow_succ] at hu
    rw [pow_add]
    linarith [show (0 : ℝ) < 2 ^ horizon m by positivity]
  have ha := logb_lt_logb (by norm_num : (1 : ℝ) < 2) hm' hhigh
  have hb := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlow
  rw [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at ha hb
  push_cast at ha
  exact ⟨hlow, by linarith, hb⟩

theorem horizon_estimates {m : ℕ} (hm : 0 < m) (hbig : 4000 ≤ logb 2 m)
    (a : ℕ → ℕ) (ha : ∀ j ∈ Icc 1 (horizon m), a j ∈ (modulus j).divisors) :
    (m : ℝ) ^ ((994 : ℝ) / 1000) < (2 : ℝ) ^ horizon m ∧
    (2 : ℝ) ^ horizon m ≤ m ∧
    (m : ℝ) / 1000 < ∑ j ∈ Icc 1 (horizon m), logMass (modulus j) (a j) := by
  obtain ⟨hlow, ha', _⟩ := horizon_size hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hi : 16 ≤ horizon m := by
    have : (16 : ℝ) ≤ horizon m := by linarith
    exact_mod_cast this
  refine ⟨?_, hlow, ?_⟩
  · apply (logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
    rw [logb_rpow_eq_mul_logb_of_pos hm', logb_pow,
      logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    linarith
  · have hs : volume (horizon m) ≤ ∑ j ∈ Icc 1 (horizon m), logMass (modulus j) (a j) :=
      sum_le_sum fun j hj => (logMass_bounds (ha j hj)).1
    exact lt_of_lt_of_le (by linarith [horizon_crossing m, volume_next hi]) hs

#print axioms greatest_horizon
#print axioms horizon_size
#print axioms horizon_estimates

end
end Erdos1183.CubicLabel.Supply
