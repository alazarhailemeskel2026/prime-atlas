import GeoLabelSphereCap
import GeoLabelRates
import GeoLabelReading

/-!
# Parameters for repeated pairs

The relevant high indices satisfy ℓ ≥ m^0.997. For all fixed T and D,
eventually every length k ≤ Tm and every gap h ≤ D m^0.96 satisfy
the estimates below. The single quantity blur bounds the rounding
perturbation of the uncentered lift and also the initial mesh offset.
Even after multiplication by any nontrivial power of q between two
coordinates, the result is at most ℓ^(-12).
-/

set_option autoImplicit false

namespace GeoLabel

open Filter Real

noncomputable section

def blur (ℓ : ℕ) : ℝ := width ℓ / (grid ℓ)^3

structure Stable (ℓ k : ℕ) : Prop extends Large ℓ where
  dim_le_depth : dim ℓ ≤ depth ℓ
  close : offset ℓ ≤ blur ℓ
  narrow : 100 * ((k:ℝ)+1) * width ℓ ≤ 1

namespace Stable

variable {ℓ k : ℕ}

theorem positive (h : Stable ℓ k) : 1 ≤ ℓ := le_trans (by decide : 1 ≤ 6) h.lower

theorem blur_pos (h : Stable ℓ k) : 0 < blur ℓ := (offset_pos _).trans_le h.close

theorem blur_le (ℓ : ℕ) : blur ℓ ≤ width ℓ :=
  div_le_self (by unfold width; positivity) (one_le_pow₀ (one_le_grid _))

theorem rounding (h : Stable ℓ k) : coeff ℓ * grid ℓ / 2 ≤ blur ℓ := by
  have hℓ : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0 < ℓ from h.positive)
  have hp := grid_pos ℓ
  unfold coeff coarse blur width
  field_simp
  linarith only [h.budget, hp]

theorem amplify (h : Stable ℓ k) {d : ℕ} (hd : d < dim ℓ) :
    (radix ℓ)^d * blur ℓ ≤ width ℓ := by
  have hm := Nat.mul_le_mul_left (depth ℓ) (show d+1 ≤ dim ℓ from hd)
  rw [Nat.mul_succ] at hm
  have hD := h.dim_le_depth
  have hb := (radix_bits h.positive).2
  have he : (radix ℓ)^d ≤ (grid ℓ)^3 := by
    rw [radix, grid, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (mul_le_mul_of_nonneg_right he h.blur_pos.le).trans
  rw [blur, mul_div_cancel₀ _ (pow_pos (grid_pos _) _).ne']

end Stable

private theorem eventually_square : ∀ᶠ ℓ : ℕ in atTop,
    dim ℓ ≤ depth ℓ ∧ offset ℓ ≤ blur ℓ := by
  have ht : Tendsto (fun ℓ : ℕ => (ℓ:ℝ)^(0.99:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.99)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 4800)]
    with ℓ hℓ hh
  have hp : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0 < ℓ from hℓ)
  have hb : 4800 * (ℓ:ℝ)^(0.01:ℝ) ≤ ℓ := by
    apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (ℓ:ℝ)^(0.01:ℝ))).trans
    rw [← rpow_add hp, show (0.99:ℝ)+0.01 = 1 by norm_num, rpow_one]
  constructor
  · have hs : dim ℓ * dim ℓ ≤ 3*ℓ := by
      have hh' := pow_le_pow_left₀ (Nat.cast_nonneg _) (dim_bound hℓ) 2
      rw [mul_pow, sq ((ℓ:ℝ)^(0.005:ℝ)), ← rpow_add hp,
        show (0.005:ℝ)+0.005 = 0.01 by norm_num] at hh'
      have he : (dim ℓ:ℝ)*dim ℓ ≤ 3*ℓ := by linarith only [hp, hh', hb]
      exact_mod_cast he
    exact (Nat.le_of_mul_le_mul_right (hs.trans (radix_bits hℓ).1) (dim_pos hℓ))
  · have hh' : (ℓ:ℝ)^12 ≤ (2:ℝ)^((ℓ:ℝ)/2) := by
      rw [← logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity), logb_pow]
      push_cast
      linarith only [hb, log_power hp]
    rw [blur, width, le_div_iff₀ (pow_pos (grid_pos _) _),
        le_div_iff₀ (by positivity : 0 < (ℓ:ℝ)^12)]
    apply (mul_le_mul_of_nonneg_left hh' (by unfold offset grid; positivity)).trans
    rw [offset, grid, ← rpow_natCast (2:ℝ) ℓ, ← rpow_mul_natCast (by norm_num),
      ← rpow_add (by norm_num : (0:ℝ)<2), ← rpow_add (by norm_num : (0:ℝ)<2)]
    push_cast
    rw [show -(7*(ℓ:ℝ)/2) + (ℓ:ℝ)*3 + (ℓ:ℝ)/2 = 0 by ring, rpow_zero]

theorem eventually_stable : ∀ᶠ ℓ : ℕ in atTop, ∀ k ≤ ℓ^2, Stable ℓ k := by
  filter_upwards [eventually_large, eventually_square] with ℓ hL h k hk
  refine ⟨hL,h.1,h.2,?_⟩
  have hh : 6 ≤ (ℓ:ℝ) := by exact_mod_cast hL.lower
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ)<6) hh
  have he : (k:ℝ) ≤ (ℓ:ℝ)^2 := by exact_mod_cast hk
  have hu : 200 ≤ (ℓ:ℝ)^10 :=
    le_trans (by norm_num : (200:ℝ) ≤ 6^10) (pow_le_pow_left₀ (by norm_num) hh _)
  have h₁ : 1 ≤ (ℓ:ℝ)^2 := one_le_pow₀ hL.base
  rw [width, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  have hv := mul_le_mul_of_nonneg_left hu (sq_nonneg (ℓ:ℝ))
  rw [← pow_add, show (2:ℕ)+10 = 12 by decide] at hv
  linarith only [hv, h₁, he]

def StableRange (T D : ℝ) (m : ℕ) : Prop :=
  ∀ ℓ : ℕ, (m:ℝ)^(0.997:ℝ) ≤ ℓ →
    (∀ k : ℕ, (k:ℝ) ≤ T*m → Stable ℓ k) ∧
    (∀ h : ℕ, (h:ℝ) ≤ D * (m:ℝ)^(0.96:ℝ) → h ≤ cutoff ℓ)

theorem eventually_stable_range (T D : ℝ) : ∀ᶠ m : ℕ in atTop, StableRange T D m := by
  have ht (b : ℝ) (hb : 0 < b) : Tendsto (fun m : ℕ => (m:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_stable
  filter_upwards [eventually_ge_atTop 1,
    (ht 0.997 (by norm_num)).eventually (eventually_ge_atTop (N:ℝ)),
    (ht 0.994 (by norm_num)).eventually (eventually_ge_atTop T),
    (ht 0.002105 (by norm_num)).eventually (eventually_ge_atTop D)] with m hm hn hT hD
  intro ℓ hℓ
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  constructor
  · intro k hk
    apply hN ℓ (Nat.cast_le.mp (hn.trans hℓ))
    have he := hk.trans (mul_le_mul_of_nonneg_right hT hp.le)
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)^(0.997:ℝ)) hℓ 2
    rw [sq, ← rpow_add hp, show (0.997:ℝ)+0.997 = 0.994 + 1 by norm_num,
      rpow_add_one hp.ne'] at hs
    exact_mod_cast he.trans hs
  · intro h hh
    apply Nat.le_floor
    have he := hh.trans (mul_le_mul_of_nonneg_right hD
      (by positivity : 0 ≤ (m:ℝ)^(0.96:ℝ)))
    have hs := rpow_le_rpow (by positivity) hℓ (by norm_num : (0:ℝ) ≤ 0.965)
    rw [← rpow_mul hp.le, show (0.997:ℝ)*0.965 = 0.002105 + 0.96 by norm_num,
      rpow_add hp] at hs
    exact he.trans hs

#print axioms Stable.amplify
#print axioms eventually_stable_range

end
end GeoLabel

/-!
# A short repeat gives small slopes

At an index whose dilation is divisible by the repeat gap, an equal
pair of uniform cells determines an integral correction to the slope.
The corrected real lift has step at most three mesh widths and follows
the exact affine progression to within blur, uniformly at every site.
-/

namespace GeoLabel

noncomputable section

variable {ℓ k x d i j : ℕ}

def theta (ℓ n : ℕ) (t : Fin (dim ℓ)) : ℝ :=
  coeff ℓ * n / (radix ℓ)^(t.val+1)

def phaseAt (ℓ x d j : ℕ) (t : Fin (dim ℓ)) : ℝ :=
  phase (grid ℓ) (coeff ℓ) (radix ℓ) x d j t

def lifted (ℓ x d : ℕ) (t : Fin (dim ℓ)) (s : ℤ) (j : ℕ) : ℝ :=
  phaseAt ℓ x d j t - (j:ℝ)*s

theorem lifted_center (t : Fin (dim ℓ)) (s : ℤ) (j : ℕ) :
    center (lifted ℓ x d t s j) =
      Y (grid ℓ) (coeff ℓ) (radix ℓ) x d j t := by
  have hh := center_sub_int (phaseAt ℓ x d j t) ((j:ℤ)*s)
  push_cast at hh
  exact hh

private def rawX (ℓ x d j : ℕ) (t : Fin (dim ℓ)) : ℝ :=
  gridRound (grid ℓ) ((x:ℝ) + j * (d:ℝ)) / (coarse ℓ * (radix ℓ)^(t.val+1))

private theorem dilation_phase (t : Fin (dim ℓ)) (x d j : ℕ) :
    phaseAt ℓ x d j t = (dilation ℓ:ℝ) * Int.fract (rawX ℓ x d j t) +
      (dilation ℓ:ℝ)*⌊rawX ℓ x d j t⌋ := by
  rw [← mul_add, Int.fract_add_floor]
  unfold phaseAt phase coeff rawX
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem fractional_gap (hl : 1 ≤ ℓ) (t : Fin (dim ℓ))
    (hx : xObs ℓ x d i t = xObs ℓ x d j t) :
    |(dilation ℓ:ℝ) * Int.fract (rawX ℓ x d j t) -
      (dilation ℓ:ℝ) * Int.fract (rawX ℓ x d i t)| ≤ width ℓ := by
  let r := (resolution ℓ:ℝ)
  let a := Int.fract (rawX ℓ x d i t)
  let b := Int.fract (rawX ℓ x d j t)
  have hh : ⌊r*a⌋ = ⌊r*b⌋ := by
    rw [xObs_eq hl, xObs_eq hl] at hx
    exact hx
  have h₁ := Int.floor_le (r*a)
  have h₂ := Int.lt_floor_add_one (r*a)
  rw [hh] at h₁ h₂
  have h₃ := Int.floor_le (r*b)
  have h₄ := Int.lt_floor_add_one (r*b)
  have hr : r = (dilation ℓ:ℝ)*ℓ^12 := by simp [r,resolution]
  have hp : 0 < (ℓ:ℝ)^12 :=
    pow_pos (by exact_mod_cast (show 0 < ℓ from hl)) _
  change |(dilation ℓ:ℝ)*b - (dilation ℓ:ℝ)*a| ≤ 1/(ℓ:ℝ)^12
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_le]
  rw [hr] at h₁ h₂ h₃ h₄
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem phase_close (h : Stable ℓ k) (t : Fin (dim ℓ)) (x d j : ℕ) :
    |theta ℓ x t + j*theta ℓ d t - phaseAt ℓ x d j t| ≤ blur ℓ := by
  have hc : 0 ≤ coeff ℓ := div_nonneg (Nat.cast_nonneg _) (pow_pos (grid_pos _) _).le
  have he := lift_error (grid_pos ℓ) hc (one_le_radix ℓ) x d j t
  unfold Z Y center at he
  rw [sub_sub_sub_cancel_right] at he
  have ha : theta ℓ x t + j*theta ℓ d t =
      coeff ℓ * ((x:ℝ)+j*(d:ℝ)) / (radix ℓ)^(t.val+1) := by
    unfold theta
    ring
  rw [ha]
  exact he.trans h.rounding

theorem lift_close (h : Stable ℓ k) (t : Fin (dim ℓ)) (x d : ℕ) (s : ℤ) (j : ℕ) :
    |theta ℓ x t + j*(theta ℓ d t - s) - lifted ℓ x d t s j| ≤ blur ℓ := by
  unfold lifted
  rw [show theta ℓ x t + j*(theta ℓ d t - s) - (phaseAt ℓ x d j t - (j:ℝ)*s) =
    theta ℓ x t + j*theta ℓ d t - phaseAt ℓ x d j t by ring]
  exact phase_close h t x d j

/-- The correction at a coordinate is an integer because the entire
gap divides the dilation. -/
theorem small_step (h : Stable ℓ k) (hij : i < j) (hgap : j-i ≤ cutoff ℓ)
    (t : Fin (dim ℓ)) (hx : xObs ℓ x d i t = xObs ℓ x d j t) :
    ∃ s : ℤ, |theta ℓ d t - s| ≤ 3 * width ℓ := by
  obtain ⟨b,hb⟩ := dvd_dilation (Nat.sub_pos_of_lt hij) hgap
  let s : ℤ := b * (⌊rawX ℓ x d j t⌋ - ⌊rawX ℓ x d i t⌋)
  have hr : ((j:ℝ)-i)*s =
      (dilation ℓ:ℝ)*⌊rawX ℓ x d j t⌋ - (dilation ℓ:ℝ)*⌊rawX ℓ x d i t⌋ := by
    rw [hb]
    unfold s
    push_cast [Nat.cast_sub hij.le]
    ring
  have hf := abs_le.mp (fractional_gap h.positive t hx)
  have hi := abs_le.mp (phase_close h t x d i)
  have hj := abs_le.mp (phase_close h t x d j)
  have h₁ := dilation_phase t x d i
  have h₂ := dilation_phase t x d j
  have he : |((j:ℝ)-i)*(theta ℓ d t - s)| ≤ 3 * width ℓ := by
    apply abs_le.mpr
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,hf.1,hf.2,
      h₁,h₂,hr,Stable.blur_le ℓ]
  have hpos : 1 ≤ (j:ℝ)-i := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hij
  rw [abs_mul, abs_of_nonneg (zero_le_one.trans hpos)] at he
  exact ⟨s,(le_mul_of_one_le_left (abs_nonneg _) hpos).trans he⟩

#print axioms lift_close
#print axioms small_step

end
end GeoLabel
