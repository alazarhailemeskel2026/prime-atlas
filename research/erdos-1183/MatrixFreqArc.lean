import MatrixFreqChar
import MatrixFreqBins

/-!
# Uniform arc counts on a finite arithmetic grid

Only one frequency varies in these estimates. The offset can include any
integer combination of the other coordinates. All intervals are closed to
allow exact coincidences on any of the frequency grids.
-/

set_option autoImplicit false

namespace MatrixFreq
noncomputable section
open Finset

variable {N : ℕ}

def grid (a A : ℝ) (i : Fin N) : ℝ := a + (i.val : ℝ)/N * A

theorem grid_diameter (a A : ℝ) (i j : Fin N) :
    |grid a A i - grid a A j| ≤ |A| := by
  unfold grid
  rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [(grid_unit i).1,(grid_unit j).2],
      by linarith [(grid_unit i).2,(grid_unit j).1]⟩)

theorem grid_scale (a A : ℝ) (i j : Fin N) :
    |(i.val:ℝ)-j.val| * |A| = |grid a A i - grid a A j| * N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have h : ((i.val:ℝ)-j.val) * A = (grid a A i - grid a A j) * N := by
    unfold grid
    field_simp
    ring
  simpa only [abs_mul,abs_of_pos hN] using congrArg abs h

/-- Sharp enough even at the last scales, where a grid may cover a tiny
fraction of a period before reduction modulo one. -/
theorem arc_count (a : ℝ) {A r : ℝ} (hA : 0 < |A|) (hr : 0 ≤ r) :
    ((univ.filter fun i : Fin N => distZ (grid a A i) ≤ r).card : ℝ)
      ≤ (|A| + 1 + 1) * (2*r*N / |A| + 1) := by
  let q := fun i : Fin N => ⌊grid a A i + 1/2⌋
  apply two_diameters _ q (by positivity) (by positivity)
  · intro i _ j _
    have hi : |grid a A i - (q i:ℝ)| ≤ 1/2 := distZ_half _
    have hj : |grid a A j - (q j:ℝ)| ≤ 1/2 := distZ_half _
    linarith only [(abs_le.mp hi).1,(abs_le.mp hj).2,
      (abs_le.mp (grid_diameter a A i j)).2]
  · intro i hi j hj he
    have hi' : |grid a A i - (q i:ℝ)| ≤ r := (mem_filter.mp hi).2
    have hj' : |grid a A j - (q j:ℝ)| ≤ r := (mem_filter.mp hj).2
    rw [he] at hi'
    have h : |grid a A i - grid a A j| ≤ 2*r := by
      rcases abs_le.mp hi' with ⟨hi₁,hi₂⟩
      rcases abs_le.mp hj' with ⟨hj₁,hj₂⟩
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [le_div_iff₀ hA]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hA.le).trans
      ((grid_scale a A i j).le.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

/-- Geometric-sum majorant, including the integer-frequency case. -/
def decay (b x : ℝ) : ℝ :=
  if distZ x = 0 then 1 else min 1 (b/distZ x)

theorem decay_nonneg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : 0 ≤ decay b x := by
  rw [decay]
  split
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg hb (distZ_nonneg _))

theorem decay_le (b x : ℝ) : decay b x ≤ 1 := by
  rw [decay]
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem decay_eq {b x : ℝ} (hb : 0 ≤ b) (h : b < distZ x) :
    decay b x = b / distZ x := by
  have hx := hb.trans_lt h
  rw [decay,if_neg hx.ne',min_eq_right ((div_le_one hx).mpr h.le)]

theorem decay_step {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    decay b x ≤ (if distZ x ≤ 2*b then 1 else 0) + decay (2*b) x / 2 := by
  split
  · exact (decay_le _ _).trans (le_add_of_nonneg_right
      (div_nonneg (decay_nonneg (by positivity) _) (by norm_num)))
  · rename_i h
    have h₂ := lt_of_not_ge h
    rw [decay_eq hb (by linarith : b < distZ x),
      decay_eq (by positivity) h₂]
    exact le_of_eq (by ring)

/-- A finite alternative to integrating the singular geometric-sum bound.
The unscaled grid has step A/N and arbitrary offset a. Every doubling of b
costs one arc count and halves the weight of the remaining sum. -/
theorem decay_sum (N m : ℕ) (a : ℝ) {A b : ℝ} (hA : 0 < |A|) (hb : 0 ≤ b) :
    (∑ i : Fin N, decay b (grid a A i)) ≤
      N/((2:ℝ)^m) + 2*(|A|+2) + m * ((|A|+2)*4*b*N / |A|) := by
  induction m generalizing b with
  | zero =>
    calc
      _ ≤ ∑ _i : Fin N, (1:ℝ) := sum_le_sum fun _ _ => decay_le _ _
      _ = N := by simp
      _ ≤ _ := by
        simp only [pow_zero,div_one,Nat.cast_zero,zero_mul,add_zero]
        exact le_add_of_nonneg_right (by positivity)
  | succ m ih =>
    have hb' : 0 ≤ 2*b := by positivity
    have hc := arc_count (N := N) a hA hb'
    calc
      _ ≤ ∑ i : Fin N, ((if distZ (grid a A i) ≤ 2*b then (1:ℝ) else 0) +
            decay (2*b) (grid a A i) / 2) :=
        sum_le_sum fun _ _ => decay_step hb _
      _ = ((univ.filter fun i : Fin N => distZ (grid a A i) ≤ 2*b).card : ℝ) +
             (∑ i : Fin N, decay (2*b) (grid a A i)) / 2 := by
        rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        simp only [div_eq_mul_inv,sum_mul]
      _ ≤ _ := by
        rw [Nat.cast_succ,pow_succ]
        apply (add_le_add hc (div_le_div_of_nonneg_right (ih hb') (by norm_num : (0:ℝ) ≤ 2))).trans
        exact le_of_eq (by ring)

#print axioms arc_count
#print axioms decay_sum

end
end MatrixFreq
