import MaskInductionPrices

/-!
# Numerical estimates for large steps

The constants are independent of the product, mask and level. A
fourth-root estimate absorbs the logarithmic loss of the stopping
band. For a critical product the gain comes from the short diameter
of the equal weight progression or from the smaller number of
noncentral assignments.
-/

set_option autoImplicit false
open Finset PilotTransfer Real
open scoped Classical
noncomputable section

namespace MaskInduction

variable {θ : Params} {c : Scale} {M κ v z : ℝ} {r g j N : ℕ}

def logCost (M v : ℝ) := 2*v + (32*M)^2/v

theorem logCost_nonneg (M : ℝ) (hv : 0 ≤ v) : 0 ≤ logCost M v :=
  add_nonneg (mul_nonneg (by norm_num) hv) (div_nonneg (sq_nonneg _) hv)

theorem log_sq_bound (hz : 0 ≤ z) (hm : 0 ≤ M) (hv : 0 < v) :
    M * (logb 2 (2+z))^2 ≤ v*z + logCost M v := by
  let x := 2 + z
  let y := x^(1/4:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := rpow_pos_of_pos hx _
  have h₁ : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have h₂ : logb 2 x ≤ 8*y := by
    have h := log_le_sub_one_of_pos hy
    unfold y at h
    rw [log_rpow hx] at h
    rw [logb, div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    have h' := mul_le_mul_of_nonneg_left h₁ hy.le
    change 1/4 * log x ≤ y - 1 at h
    linarith only [h,h']
  have h₃ : 0 ≤ logb 2 x := by
    rw [logb]
    exact div_nonneg (log_nonneg (show 1 ≤ x by unfold x; linarith))
      (log_nonneg (by norm_num))
  have h₄ : y^4 = x := by
    unfold y
    rw [← rpow_mul_natCast hx.le]
    norm_num
  have h₅ : 64 * M * y^2 ≤ v*x + (32*M)^2/v := by
    rw [← h₄, ← sub_le_iff_le_add', le_div_iff₀ hv]
    linarith only [sq_nonneg (v*y^2-32*M)]
  have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₃ h₂ 2) hm
  unfold logCost
  change M * (logb 2 x)^2 ≤ _
  calc
    _ ≤ 64 * M * y^2 := h₆.trans (le_of_eq (by ring))
    _ ≤ _ := h₅.trans (le_of_eq (by unfold x; ring))

theorem log_two_add (hz : 0 ≤ z) : 1 ≤ logb 2 (2+z) := by
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_right hz)
  rwa [logb_self_eq_one (by norm_num)] at h

def lossCost (θ : Params) (c : Scale) (M : ℝ) :=
  logCost M (rho θ / 10000) + rho θ / 4000 * c.critical

def reserve (θ : Params) (c : Scale) (M : ℝ) :=
  (2:ℝ)^(max (lossCost θ c M) (max 5 (2 + logCost 5 (1/4))))

theorem reserve_large (θ : Params) (c : Scale) (M : ℝ) : 32 ≤ reserve θ c M := by
  have h : (5:ℝ) ≤ max (lossCost θ c M) (max 5 (2 + logCost 5 (1/4))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hh := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
  norm_num at hh
  exact hh

theorem reserve_one (θ : Params) (c : Scale) (M : ℝ) : 1 ≤ reserve θ c M :=
  (show (1:ℝ) ≤ 32 by norm_num).trans (reserve_large _ _ _)

theorem rate_inequalities (h : κ ≤ xi θ / 10^14) :
    8*κ ≤ rho θ / 10000 ∧ 192*κ ≤ rho θ / 4 ∧ 8*κ ≤ 0.001 := by
  unfold rho
  have hp := xi_pos θ
  have hu := xi_le_one θ
  constructor
  · linarith only [h,hp]
  constructor <;> linarith only [h,hp,hu]

def Paid (θ : Params) (c : Scale) (M : ℝ) (F : Factor) (N r j : ℕ) : Prop :=
  (N : ℝ) * stepLoss F.d r ≤
    reserve θ c M * (F.H.size : ℝ) * (2:ℝ)^(rho θ / 4 * deficit F.H) ∧
  (j:ℝ) ≤ (c.critical : ℝ) + 1000 * deficit F.H

namespace Factor
variable (F : Factor)

theorem gain_ge_one (θ : Params) :
    1 ≤ (2:ℝ)^(rho θ / 4 * deficit F.H) :=
  Real.one_le_rpow (by norm_num)
    (mul_nonneg (div_nonneg (rho_pos θ).le (by norm_num))
      (zero_le_one.trans (deficit_ge_one F.H)))

theorem paid_of_loss (hn : N ≤ F.H.size)
    (hd : stepLoss F.d r ≤ reserve θ c M * (2:ℝ)^(rho θ / 4 * deficit F.H))
    (hj : (j:ℝ) ≤ (c.critical:ℝ) + 1000 * deficit F.H) : Paid θ c M F N r j := by
  refine ⟨?_,hj⟩
  exact (mul_le_mul (Nat.cast_le.mpr hn) hd (stepLoss_pos _ _).le
    (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

theorem paid_short (hn : N ≤ F.H.size) (hr : F.d ≤ r)
    (hj : (j:ℝ) ≤ (c.critical:ℝ) + 1000 * deficit F.H) (θ : Params) (M : ℝ) :
    Paid θ c M F N r j := by
  apply F.paid_of_loss hn _ hj
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (F.run.1.trans_le hr)
  have h : stepLoss F.d r ≤ 1 := max_le le_rfl
    ((div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hr))
  exact h.trans (one_le_mul_of_one_le_of_one_le (reserve_one _ _ _) (F.gain_ge_one θ))

theorem paid_noncritical (hn : N ≤ F.H.size) (hm : 0 ≤ M)
    (hk : κ ≤ xi θ / 10^14) (hj : j ≤ F.z)
    (hb : (F.z:ℝ) ≤ (c.critical : ℝ) + 1000 * deficit F.H)
    (hd : stepLoss F.d r ≤ (2:ℝ)^(M*(logb 2 (2 + F.z))^2 + 8*κ*(F.z:ℝ))) :
    Paid θ c M F N r j := by
  apply F.paid_of_loss hn _ ((Nat.cast_le.mpr hj).trans hb)
  refine hd.trans ?_
  unfold reserve
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
  unfold lossCost
  have h₁ := log_sq_bound (Nat.cast_nonneg F.z) hm (div_pos (rho_pos θ) (by norm_num : (0:ℝ)<10000))
  have h₂ := mul_le_mul_of_nonneg_right (rate_inequalities hk).1 (Nat.cast_nonneg F.z)
  have h₃ := mul_le_mul_of_nonneg_left hb (rho_pos θ).le
  have h₄ := mul_nonneg (rho_pos θ).le (Nat.cast_nonneg F.z)
  linarith only [h₁,h₂,h₃,h₄]

theorem paid_small_span (hn : N ≤ F.H.size) (hk : κ ≤ xi θ / 10^14)
    (hj : (j:ℝ) ≤ (c.critical : ℝ) + 1000 * deficit F.H)
    (hr : 0 < r) (hg : F.d * F.z^6 < g)
    (hp : (g:ℝ) ≤ 2*r*((1 + (F.z:ℝ))^4 * (2:ℝ)^(192*κ * deficit F.H)))
    (M : ℝ) : Paid θ c M F N r j := by
  apply F.paid_of_loss hn _ hj
  refine max_le (one_le_mul_of_one_le_of_one_le (reserve_one _ _ _) (F.gain_ge_one θ)) ?_
  have h₁ : 1 ≤ (F.z:ℝ) := by
    exact_mod_cast (show 1 ≤ F.z from F.positive.trans_le F.run.card)
  have h₂ : 0 < (F.z:ℝ) := zero_lt_one.trans_le h₁
  have h₃ : (1+(F.z:ℝ))^4 ≤ 16*(F.z:ℝ)^6 := by
    calc
      _ ≤ (2*(F.z:ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 16*(F.z:ℝ)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) (by norm_num)
  have h₄ := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right (rate_inequalities hk).2.1
      (zero_le_one.trans (deficit_ge_one F.H)))
  apply (div_le_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))).mpr
  apply le_of_mul_le_mul_right _ (pow_pos h₂ 6)
  calc
    _ ≤ (g:ℝ) := by exact_mod_cast hg.le
    _ ≤ _ := hp
    _ ≤ 2*r*(16*(F.z:ℝ)^6 * (2:ℝ)^(rho θ / 4 * deficit F.H)) := by
      gcongr
    _ = 32*(2:ℝ)^(rho θ / 4 * deficit F.H)*r*(F.z:ℝ)^6 := by ring
    _ ≤ _ := by gcongr; exact reserve_large _ _ _

end Factor

theorem poly_le_exp (hz : 0 ≤ z) :
    z*(1+z)^4 ≤ (2:ℝ)^(5 * (logb 2 (2+z))^2) := by
  have ht := log_two_add hz
  calc
    _ ≤ (2+z)*(2+z)^4 := by gcongr <;> linarith
    _ = (2+z)^5 := by ring
    _ = ((2:ℝ)^(logb 2 (2+z)))^5 := by
      rw [rpow_logb (by norm_num) (by norm_num) (by positivity)]
    _ ≤ _ := by
      rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith only [ht]

theorem stepLoss_le {d : ℕ} (hr : 0 < r) (hk : 0 ≤ κ) (hz : 0 ≤ z)
    (hd : d ≤ 2*g)
    (hp : (g:ℝ) ≤ 2*r*((1+z)^4 * (2:ℝ)^(8*κ*z))) :
    stepLoss d r ≤ 4*(1+z)^4 * (2:ℝ)^(8*κ*z) := by
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by linarith))) (one_le_rpow (by norm_num) (by positivity))
  apply (div_le_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))).mpr
  calc
    _ ≤ 2*(g:ℝ) := by exact_mod_cast hd
    _ ≤ 2*(2*r*((1+z)^4 * (2:ℝ)^(8*κ*z))) := by gcongr
    _ = _ := by ring


theorem stepLoss_band {d j₀ : ℕ} (hr : 0 < r) (hg : 0 < g) (hk : 0 ≤ κ)
    (hz : 0 ≤ z) (hd : (d:ℝ) ≤ 2*j₀*z)
    (hp : (g:ℝ) ≤ 2*r*((1+z)^4 * (2:ℝ)^(8*κ*z)))
    (hl : logb 2 ((j₀:ℝ) / g) ≤ 15*(logb 2 (2+z))^2)
    (hj : 0 < j₀) : stepLoss d r ≤ (2:ℝ)^(22*(logb 2 (2 + z))^2 + 8*κ*z) := by
  apply max_le (one_le_rpow (by norm_num) (by positivity))
  apply (div_le_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))).mpr
  let y := (logb 2 (2+z))^2
  have h₁ : (j₀:ℝ) ≤ (2:ℝ)^(15*y)*g := by
    apply (div_le_iff₀ (by exact_mod_cast hg : 0 < (g:ℝ))).mp
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl
    rwa [rpow_logb (by norm_num) (by norm_num) (by positivity)] at h
  have h₂ : 1 ≤ y := one_le_pow₀ (log_two_add hz)
  have h₃ : 4 ≤ (2:ℝ)^(2*y) :=
    calc
      _ = (2:ℝ)^(2:ℝ) := by norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    _ ≤ _ := hd
    _ ≤ 2*((2:ℝ)^(15*y)*g)*z := by gcongr
    _ ≤ 2*((2:ℝ)^(15*y)*(2*r*((1+z)^4 * (2:ℝ)^(8*κ*z))))*z := by gcongr
    _ = 4*(2:ℝ)^(15*y)*(z*(1+z)^4)*(2:ℝ)^(8*κ*z)*r := by ring
    _ ≤ (2:ℝ)^(2*y)*(2:ℝ)^(15*y)*(2:ℝ)^(5*y)*(2:ℝ)^(8*κ*z)*r := by
      have h₄ := poly_le_exp hz
      gcongr
    _ = _ := by
      simp only [← rpow_add (by norm_num : (0:ℝ)<2)]
      unfold y
      ring_nf


theorem Factor.paid_noncentral (F : Factor) (hk : κ ≤ xi θ / 10^14)
    (hj : (j:ℝ) ≤ (c.critical : ℝ) + 1000 * deficit F.H)
    (hc : 1000 * deficit F.H < (F.z:ℝ))
    (hn : (N:ℝ) ≤ F.z * (2:ℝ)^(24 * deficit F.H))
    (hd : stepLoss F.d r ≤ 4*(1+(F.z:ℝ))^4 * (2:ℝ)^(8*κ*(F.z:ℝ))) (M : ℝ) :
    Paid θ c M F N r j := by
  refine ⟨?_,hj⟩
  let y := (logb 2 (2+(F.z:ℝ)))^2
  have h₁ : 5*y ≤ 1/4 * (F.z:ℝ) + logCost 5 (1/4) :=
    log_sq_bound (Nat.cast_nonneg F.z) (by norm_num) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right (rate_inequalities hk).2.2 (Nat.cast_nonneg F.z)
  have h₃ : deficit F.H = (F.z:ℝ) - height F.H := rfl
  have h₄ : 0 ≤ reserve θ c M := zero_le_one.trans (reserve_one _ _ _)
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg h₄ (Nat.cast_nonneg _)) (F.gain_ge_one θ))
  calc
    _ ≤ (F.z * (2:ℝ)^(24 * deficit F.H)) *
        (4*(1+(F.z:ℝ))^4 * (2:ℝ)^(8*κ*(F.z:ℝ))) :=
      mul_le_mul hn hd (stepLoss_pos _ _).le (by positivity)
    _ = (2:ℝ)^(2:ℝ) * ((F.z:ℝ)*(1+(F.z:ℝ))^4) * (2:ℝ)^(24 * deficit F.H) *
        (2:ℝ)^(8*κ*(F.z:ℝ)) := by norm_num; ring
    _ ≤ (2:ℝ)^(2:ℝ) * (2:ℝ)^(5*y) * (2:ℝ)^(24 * deficit F.H) *
        (2:ℝ)^(8*κ*(F.z:ℝ)) := by gcongr; exact poly_le_exp (Nat.cast_nonneg _)
    _ ≤ reserve θ c M * F.H.size := by
      rw [← height_power]
      unfold reserve
      simp only [← rpow_add (by norm_num : (0:ℝ)<2)]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      refine le_trans ?_ (add_le_add ((le_max_right _ _).trans (le_max_right _ _)) le_rfl)
      linarith only [hc,h₁,h₂,h₃,deficit_ge_one F.H]

#print axioms log_sq_bound
#print axioms Factor.paid_short
#print axioms Factor.paid_noncritical
#print axioms Factor.paid_small_span
#print axioms stepLoss_le
#print axioms stepLoss_band
#print axioms Factor.paid_noncentral
end MaskInduction
