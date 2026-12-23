import StageRawRates
import Mathlib.Data.Nat.Log

/-!
# Rounding the two block cutoffs

The least allowed dyadic integer at least r exists even for r below one.
A separating class at m^0.80 remains separated at the dyadic level
specified by m^0.80/4. For an introduction block the local depth is
at most one plus its dyadic index, so the number of possible orientations
per pivot is at most 8 m².
-/

set_option autoImplicit false
open Real StageBudgets
noncomputable section

namespace LabelTree

def index (r : ℝ) : ℕ := Nat.clog 2 ⌈r⌉₊

def dyad (r : ℝ) : ℝ := ((2 ^ index r : ℕ) : ℝ)

def introCut (m : ℕ) : ℝ := 2 * (m : ℝ) ^ (1.001 : ℝ)

theorem index_mono : Monotone index :=
  fun _ _ h => Nat.clog_mono_right _ (Nat.ceil_mono h)

theorem dyad_mono : Monotone dyad :=
  fun _ _ h => Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (index_mono h))

theorem dyad_least (r : ℝ) (j : ℕ) : index r ≤ j ↔ r ≤ ((2 ^ j : ℕ) : ℝ) :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).trans Nat.ceil_le

theorem le_dyad (r : ℝ) : r ≤ dyad r :=
  (dyad_least r (index r)).mp le_rfl

theorem dyad_level (j : ℕ) : dyad (((2 : ℕ) ^ j : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) := by
  unfold dyad index
  rw [Nat.ceil_natCast, Nat.clog_pow _ _ (by decide)]

theorem dyad_le (r : ℝ) : dyad r ≤ max 1 (2*r) := by
  unfold dyad
  cases h : index r with
  | zero =>
    rw [pow_zero, Nat.cast_one]
    exact le_max_left _ _
  | succ j =>
    have h' : ((2 ^ j : ℕ) : ℝ) < r :=
      lt_of_not_ge (fun he => Nat.not_succ_le_self j (h.ge.trans ((dyad_least r j).mpr he)))
    refine le_trans ?_ (le_max_right _ _)
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    exact mul_le_mul_of_nonneg_left h'.le (by norm_num)

theorem dyad_quarter {r : ℝ} (h : 1 ≤ r) : dyad (r/4) ≤ r :=
  (dyad_le _).trans (max_le h (by linarith only [h]))

theorem introCut_mono : Monotone introCut :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num)) (by norm_num)

theorem introCut_bound {m : ℕ} (hm : 1 ≤ m) :
    dyad (introCut m) ≤ 4 * (m : ℝ) ^ 2 := by
  have h : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hu : (m : ℝ) ^ (1.001 : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h (by norm_num)
  refine (dyad_le _).trans (max_le ?_ ?_)
  · linarith only [one_le_pow₀ (n := 2) h]
  · unfold introCut
    linarith only [hu]

theorem local_orientations {V : Type} {t : Plan V} {m : ℕ} (hm : 1 ≤ m)
    (ht : t.depth ≤ index (introCut m) + 1) :
    ((2 ^ t.depth : ℕ) : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by
  refine (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) ht)).trans ?_
  rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  change dyad (introCut m) * 2 ≤ _
  linarith only [introCut_bound hm]

#print axioms dyad_quarter
#print axioms local_orientations

end LabelTree
