import PilotTransfer
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summable savings and uniform coefficients for mask induction

All exponents use base two. The two packing losses have smaller
exponents than their respective savings. The polynomial factor from
the number of support points and level multiplicity is summed over
arbitrary finite groups, with no dependence on the interval length.

The final recurrence uses the explicit coefficients
C(s) = 2 A (1+B)^(m-s), with natural subtraction. Both the cutoff m
and the uniform bound are chosen before the interval and the pilot.
-/

set_option autoImplicit false
open Finset PilotTransfer
noncomputable section

namespace MaskInduction

def decay (v : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (-v * n)

theorem decay_pos (v : ℝ) (n : ℕ) : 0 < decay v n :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem decay_pow (v : ℝ) (n : ℕ) : decay v n = ((2 : ℝ) ^ (-v)) ^ n :=
  Real.rpow_mul_natCast (by norm_num) _ _

theorem decay_le_one {v : ℝ} (hv : 0 ≤ v) (n : ℕ) : decay v n ≤ 1 := by
  rw [decay_pow]
  exact pow_le_one₀ (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hv))

theorem decay_mono {u v : ℝ} (hu : u ≤ v) (n : ℕ) : decay v n ≤ decay u n :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg _))

theorem absorb (u v : ℝ) (n : ℕ) :
    decay v n * (2 : ℝ) ^ (u * n) = decay (v-u) n := by
  unfold decay
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

/-- The constants in the pilot and mask estimates. -/
def xi (θ : Params) : ℝ := -Real.logb 2 (1-θ.p)
def rho (θ : Params) : ℝ := xi θ / 1000
def sigma (θ : Params) : ℝ := rho θ / 100
def omegaRate (θ : Params) : ℝ := xi θ / 10^12

def r₀ (θ : Params) : ℕ := ⌈30000000 / sigma θ⌉₊
def packRate (θ : Params) : ℝ := 3 / (r₀ θ : ℝ)
def recRate (θ : Params) : ℝ := sigma θ / 4
def weightedRate (θ : Params) : ℝ := rho θ / 4000
def stepRate (θ : Params) (K : ℕ) : ℝ := sigma θ / (4 * K)

theorem q_pos (θ : Params) : 0 < 1 - θ.p := by linarith [θ.p_half]

theorem xi_pos (θ : Params) : 0 < xi θ := by
  have h : 1 - θ.p < 1 := sub_lt_self _ θ.p_pos
  have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (q_pos θ) h
  rw [Real.logb_one] at this
  exact neg_pos.mpr this

theorem xi_le_one (θ : Params) : xi θ ≤ 1 := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (show 1 / (2 : ℝ) ≤ 1 - θ.p by linarith [θ.p_half])
  rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at h
  unfold xi
  linarith

theorem rho_pos (θ : Params) : 0 < rho θ := div_pos (xi_pos θ) (by norm_num)
theorem sigma_pos (θ : Params) : 0 < sigma θ := div_pos (rho_pos θ) (by norm_num)

theorem step_pos (θ : Params) {K : ℕ} (hk : 0 < K) : 0 < stepRate θ K :=
  div_pos (sigma_pos θ) (by positivity)

theorem q_pow (θ : Params) (n : ℕ) : (1-θ.p)^n = decay (xi θ) n := by
  rw [decay_pow, xi, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) (q_pos θ)]

theorem q_le_decay (θ : Params) (n : ℕ) : (1-θ.p)^n ≤ decay (sigma θ) n := by
  rw [q_pow]
  apply decay_mono
  unfold sigma rho
  linarith [xi_pos θ]

theorem exposed_decay (θ : Params) (n : ℕ) :
    (2 : ℝ) ^ (omegaRate θ * n) * (1-θ.p)^n ≤ decay (sigma θ) n := by
  rw [q_pow, mul_comm, absorb]
  apply decay_mono
  unfold sigma rho omegaRate
  linarith [xi_pos θ]

theorem r₀_bound (θ : Params) : 30000000 ≤ sigma θ * (r₀ θ : ℝ) := by
  rw [mul_comm]
  exact (div_le_iff₀ (sigma_pos θ)).mp (Nat.le_ceil _)

theorem r₀_pos (θ : Params) : 0 < (r₀ θ : ℝ) :=
  Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos (by norm_num) (sigma_pos θ)))

theorem packRate_le (θ : Params) : packRate θ ≤ sigma θ / 10000000 := by
  apply (div_le_iff₀ (r₀_pos θ)).mpr
  linarith [r₀_bound θ]

theorem rec_gap (θ : Params) : 0 < recRate θ - packRate θ := by
  unfold recRate
  linarith [packRate_le θ, sigma_pos θ]

theorem weighted_gap (θ : Params) : 0 < weightedRate θ - packRate θ := by
  have h := packRate_le θ
  unfold sigma at h
  unfold weightedRate
  linarith [h, rho_pos θ]

/-- A single majorant covers z(z+1) and z+1 in the two sums. -/
def envelope (v : ℝ) (n : ℕ) := ((n : ℝ) + 1)^2 * decay v n

def series (v : ℝ) : ℝ := ∑' n : ℕ, envelope v n

theorem envelope_nonneg (v : ℝ) (n : ℕ) : 0 ≤ envelope v n :=
  mul_nonneg (sq_nonneg _) (decay_pos _ _).le

theorem envelope_summable {v : ℝ} (hv : 0 < v) : Summable (envelope v) := by
  let r := (2 : ℝ)^(-v)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < r from Real.rpow_pos_of_pos (by norm_num) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hv)
  have h (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k hr
  apply (((h 2).add ((h 1).mul_left 2)).add (h 0)).congr
  intro n
  simp only [envelope, decay_pow, r]
  ring

theorem series_nonneg (v : ℝ) : 0 ≤ series v := tsum_nonneg (envelope_nonneg v)

theorem envelope_sum {v : ℝ} (hv : 0 < v) (S : Finset ℕ) :
    ∑ n ∈ S, envelope v n ≤ series v :=
  (envelope_summable hv).sum_le_tsum S (fun n _ => envelope_nonneg v n)

/-- The coefficient is constant from m onwards. -/
def coeff (A B : ℝ) (m s : ℕ) : ℝ := 2 * A * (1+B)^(m-s)

structure Budget (A B t : ℝ) (C : ℕ → ℝ) : Prop where
  antitone : Antitone C
  lower : ∀ s, A ≤ C s
  closes : ∀ s, A + B * decay t s * C (s+1) ≤ C s

theorem coefficient_exists {A B t : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) (ht : 0 < t) :
    ∃ m : ℕ, Budget A B t (coeff A B m) := by
  have ha₀ : 0 < A := zero_lt_one.trans_le ha
  have hb₀ : 0 < B := zero_lt_one.trans_le hb
  have h₁ : 1 ≤ 1+B := le_add_of_nonneg_right hb₀.le
  have hq : (2 : ℝ)^(-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1/2 : ℝ) / B by positivity) hq
  have hlow (s : ℕ) : A ≤ coeff A B m s :=
    (show A ≤ 2*A by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁))
  refine ⟨m, ⟨?_, hlow, ?_⟩⟩
  · intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.sub_le_sub_left hij _))
      (by positivity)
  intro s
  have hnext := ha₀.trans_le (hlow (s+1))
  by_cases hs : m ≤ s
  · have hhalf : B * decay t s ≤ 1/2 := by
      rw [mul_comm, decay_pow]
      apply (le_div_iff₀ hb₀).mp
      exact (pow_le_pow_of_le_one (Real.rpow_nonneg (by norm_num) _) hq.le hs).trans hm.le
    have he : coeff A B m s = 2*A := by simp [coeff, Nat.sub_eq_zero_of_le hs]
    have he' : coeff A B m (s+1) = 2*A := by
      simp [coeff, Nat.sub_eq_zero_of_le (show m ≤ s+1 by omega)]
    have h := mul_le_mul_of_nonneg_right hhalf hnext.le
    rw [he'] at h
    rw [he, he']
    linarith
  · have he : coeff A B m s = (1+B)*coeff A B m (s+1) := by
      unfold coeff
      rw [show m-s = m-(s+1)+1 by omega, pow_succ]
      ring
    have hle : B * decay t s ≤ B := mul_le_of_le_one_right hb₀.le (decay_le_one ht.le s)
    rw [he, add_mul, one_mul]
    exact add_le_add (hlow _) (mul_le_mul_of_nonneg_right hle hnext.le)

#print axioms rec_gap
#print axioms weighted_gap
#print axioms envelope_summable
#print axioms coefficient_exists
end MaskInduction
