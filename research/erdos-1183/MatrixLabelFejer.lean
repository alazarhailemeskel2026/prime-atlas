import MatrixLabelTest
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# A normalized Fejér cell test

The trigonometric polynomial is scaled by π²/4, so it is at least one
on a closed centered cell. A frequency h occurs once for each ordered
pair of indices with difference h. Keeping those pairs separate gives
the usual triangular coefficients without a separate multiplicity count.
-/

set_option autoImplicit false

namespace MatrixLabel.Fourier
open MatrixFreq Finset Real
noncomputable section

variable {R : ℕ}

def weight : ℝ := π^2 / 4

theorem weight_one : 1 ≤ weight := by
  unfold weight
  nlinarith [Real.two_le_pi]

theorem weight_pos : 0 < weight := zero_lt_one.trans_le weight_one

def amp (R : ℕ) : ℝ := weight / (R : ℝ)^2

def kernel (R : ℕ) (x : ℝ) : ℝ := amp R * ‖dirichlet R x‖^2

theorem amp_nonneg (R : ℕ) : 0 ≤ amp R := div_nonneg weight_pos.le (sq_nonneg _)

theorem kernel_nonneg (R : ℕ) (x : ℝ) : 0 ≤ kernel R x :=
  mul_nonneg (amp_nonneg R) (sq_nonneg _)

theorem chi_upper (x : ℝ) : ‖chi x-1‖ ≤ 2*π*|x| := by
  have h : |Real.sin (π*x)| ≤ |π*x| := Real.abs_sin_le_abs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  rw [chi_sin,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem dirichlet_cell (hR : 0 < R) {x : ℝ} (hx : |x| ≤ 1 / (2*(R:ℝ))) :
    2 * (R : ℝ) ≤ π * ‖dirichlet R x‖ := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  by_cases he : x = 0
  · rw [he]
    have h : dirichlet R 0 = (R : ℂ) := by simp [dirichlet]
    rw [h,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right Real.two_le_pi hr.le
  have hhalf : |(R : ℝ) * x| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos hr]
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  have hlow := chi_lower hhalf
  rw [← dirichlet_gap,norm_mul,abs_mul,abs_of_pos hr] at hlow
  have hu := mul_le_mul_of_nonneg_left (chi_upper x) (norm_nonneg (dirichlet R x))
  apply le_of_mul_le_mul_right _ (abs_pos.mpr he)
  linarith

theorem kernel_cell (hR : 0 < R) {x : ℝ} (hx : |x| ≤ 1 / (2*(R:ℝ))) : 1 ≤ kernel R x := by
  have h := pow_le_pow_left₀ (by positivity) (dirichlet_cell hR hx) 2
  unfold kernel amp weight
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem kernel_period (R : ℕ) (x : ℝ) (t : ℤ) : kernel R (x-t) = kernel R x := by
  have h : chi (x-t) = chi x := by simp [chi_sub]
  have hd : dirichlet R (x-t) = dirichlet R x := by
    unfold dirichlet
    exact sum_congr rfl fun j _ => by rw [chi_nat_mul,chi_nat_mul,h]
  rw [kernel,kernel,hd]

theorem kernel_close (hR : 0 < R) {x : ℝ} (t : ℤ)
    (hx : |x-t| ≤ 1 / (2*(R:ℝ))) : 1 ≤ kernel R x := by
  rw [← kernel_period R x t]
  exact kernel_cell hR hx

abbrev Pair (R : ℕ) := Fin R × Fin R

def mode (p : Pair R) : ℤ := (p.1.val : ℤ) - p.2.val

theorem mode_lt (p : Pair R) : |mode p| < (R : ℤ) := by
  unfold mode
  rw [abs_lt]
  omega

theorem mode_zero (p : Pair R) : mode p = 0 ↔ p.1 = p.2 := by
  unfold mode
  rw [sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]

/-- A coefficient already translated to a fixed center c. -/
def coef (c : ℝ) (p : Pair R) : ℂ := (amp R : ℂ) * chi (-(mode p : ℝ) * c)

theorem coef_norm (c : ℝ) (p : Pair R) : ‖coef c p‖ = amp R := by
  rw [coef,norm_mul,chi_norm,mul_one,Complex.norm_of_nonneg (amp_nonneg _)]

theorem dirichlet_fin (R : ℕ) (x : ℝ) :
    dirichlet R x = ∑ i : Fin R, chi (i.val*x) :=
  (Fin.sum_univ_eq_sum_range (fun t => chi (t*x)) R).symm

theorem kernel_expand (R : ℕ) (x c : ℝ) :
    (kernel R (x-c) : ℂ) =
      ∑ p : Pair R, coef c p * chi ((mode p : ℝ)*x) := by
  have hstar (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj z).symm
  unfold kernel
  rw [Complex.ofReal_mul,hstar,dirichlet_fin,star_sum,sum_mul_sum,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← chi_sub,coef,mul_assoc,← chi_add]
  congr 2
  simp only [mode,Int.cast_sub,Int.cast_natCast]
  ring

theorem coef_mass (hR : 0 < R) (c : ℝ) :
    ∑ p : Pair R, ‖coef c p‖ = weight := by
  simp only [coef_norm,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,amp]
  rw [← sq,mul_div_cancel₀ _ (by positivity)]

theorem coef_mean (hR : 0 < R) (c : ℝ) :
    (∑ p : Pair R, if mode p = 0 then coef c p else 0) = ((weight / R : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin R) : (∑ j : Fin R, if mode (i,j) = 0 then coef c (i,j) else 0) =
      (amp R : ℂ) := by
    simp only [mode_zero]
    rw [sum_ite_eq,if_pos (mem_univ i)]
    simp [coef,mode]
  simp_rw [h]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e : (R : ℝ) * amp R = weight / R := by
    unfold amp
    field_simp
  simpa only [Complex.ofReal_mul,Complex.ofReal_natCast] using congrArg Complex.ofReal e

#print axioms kernel_cell
#print axioms kernel_expand
#print axioms coef_mean

end
end MatrixLabel.Fourier
