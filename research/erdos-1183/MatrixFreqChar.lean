import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.GeomSum

/-!
# Circle characters for the matrix tests

These estimates use a centered representative, assigning the right endpoint
of a half-open unit interval to the next interval. Both the elementary
phase separation and the trivial bound for a finite sum include exact ties.
-/

set_option autoImplicit false

namespace MatrixFreq
noncomputable section
open Finset Real

def chi (x : ℝ) : ℂ := Complex.exp (((2*π*x : ℝ) : ℂ)*Complex.I)
def centered (x : ℝ) : ℝ := x - ⌊x+1/2⌋
def distZ (x : ℝ) : ℝ := |centered x|
def dirichlet (n : ℕ) (x : ℝ) : ℂ := ∑ k ∈ range n, chi (k*x)

@[simp] theorem chi_zero : chi 0 = 1 := by simp [chi]

@[simp] theorem chi_int (n : ℤ) : chi n = 1 := by
  unfold chi
  rw [mul_comm (2*π) (n : ℝ), Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I n

@[simp] theorem chi_norm (x : ℝ) : ‖chi x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem chi_add (x y : ℝ) : chi (x+y) = chi x * chi y := by
  unfold chi
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem chi_neg (x : ℝ) : chi (-x) = star (chi x) := by
  unfold chi
  rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg (2*π),Complex.ofReal_neg,neg_mul,mul_neg]

theorem chi_sub (x y : ℝ) : chi (x-y) = chi x * star (chi y) := by
  rw [sub_eq_add_neg,chi_add,chi_neg]

@[simp] theorem chi_centered (x : ℝ) : chi (centered x) = chi x := by
  rw [centered,chi_sub,chi_int,star_one,mul_one]

theorem chi_nat_mul (n : ℕ) (x : ℝ) : chi (n*x) = chi x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,chi_add,ih,pow_succ]

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,prod_insert h,chi_add,ih]

theorem distZ_half (x : ℝ) : distZ x ≤ 1/2 := by
  rw [distZ,centered,← round_eq]
  exact abs_sub_round x

theorem distZ_le (x : ℝ) (t : ℤ) : distZ x ≤ |x-t| := by
  rw [distZ,centered,← round_eq]
  exact round_le x t

theorem distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

theorem distZ_of_half {x : ℝ} (hx : |x| ≤ 1/2) : distZ x = |x| := by
  rcases (abs_le.mp hx).2.eq_or_lt with h|h
  · rw [h]
    norm_num [distZ,centered]
  · have hz : ⌊x + 1/2⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨by linarith [(abs_le.mp hx).1],by linarith⟩
    rw [distZ,centered,hz,Int.cast_zero,sub_zero]

theorem dirichlet_gap (n : ℕ) (x : ℝ) : dirichlet n x * (chi x-1) = chi (n*x)-1 := by
  simp only [dirichlet,chi_nat_mul,geom_sum_mul]

theorem dirichlet_bound (n : ℕ) (x : ℝ) : ‖dirichlet n x‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simp

theorem chi_sin (x : ℝ) : ‖chi x - 1‖ = 2 * |Real.sin (π*x)| := by
  have ht : (chi x - 1)*chi (-(x/2)) = chi (x/2) - chi (-(x/2)) := by
    rw [sub_mul,one_mul,← chi_add,show x + -(x/2) = x/2 by ring]
  have hi : chi (x/2) - chi (-(x/2)) = ((2 * Real.sin (π*x) : ℝ) : ℂ) * Complex.I := by
    unfold chi
    rw [show 2*π*(x/2) = π*x by ring, show 2*π * -(x/2) = -(π*x) by ring]
    apply Complex.ext
    · rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
      rw [sub_self,Complex.mul_I_re,Complex.ofReal_im,neg_zero]
    · rw [Complex.sub_im,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg,
        Complex.mul_I_im,Complex.ofReal_re]
      ring
  have hh := congrArg norm (ht.trans hi)
  simpa only [norm_mul,chi_norm,mul_one,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] using hh

theorem chi_lower {x : ℝ} (h : |x| ≤ 1/2) : 4*|x| ≤ ‖chi x-1‖ := by
  have hπ : |π*x| ≤ π/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have h' := Real.mul_abs_le_abs_sin hπ
  rw [abs_mul,abs_of_pos Real.pi_pos, ← mul_assoc,
    div_mul_cancel₀ _ Real.pi_pos.ne'] at h'
  rw [chi_sin]
  linarith

theorem chi_dist (x : ℝ) : 4*distZ x ≤ ‖chi x-1‖ := by
  simpa only [distZ,chi_centered] using chi_lower (x := centered x) (distZ_half x)

theorem dirichlet_dist (n : ℕ) (x : ℝ) : 2 * distZ x * ‖dirichlet n x‖ ≤ 1 := by
  have up : ‖chi (n*x) - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [chi_norm,norm_one]
    norm_num
  rw [← dirichlet_gap,norm_mul,mul_comm] at up
  linarith [mul_le_mul_of_nonneg_right (chi_dist x) (norm_nonneg (dirichlet n x))]

#print axioms chi_lower
#print axioms dirichlet_dist

end
end MatrixFreq
