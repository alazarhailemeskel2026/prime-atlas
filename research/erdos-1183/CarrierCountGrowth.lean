import CarrierCountExponent
import Mathlib.Data.Nat.Choose.Sum

/-!
# Uniform size of the finite projection bound

The binomial factor costs at most log₂(27/4) bits per unit of T.
The two other factors together cost at most 43200 X^0.99 bits for
large X. This gives the stated asymptotic coefficient with a uniform
error, including all positive r ≤ X³.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter
noncomputable section

def slots (T L : ℕ) := (8*T+L-1)/L

def overhead (T L b : ℕ) := (T^2*(b-1)+1) * (1+T*(b-1))^(slots T L)

def fixedBound (X r : ℕ) (η : ℝ) :=
  let T := ⌊η * X⌋₊
  overhead T (factorCut X - 1) (r^3) * (3*T).choose T

variable {X r T L b : ℕ} {η ε lam : ℝ}

theorem binomial_le (T : ℕ) : ((3*T).choose T : ℝ) ≤ (27/4:ℝ)^T := by
  rw [div_pow,le_div_iff₀' (by positivity)]
  calc
    _ = (1:ℝ)^T * 2^(3*T-T) * (3*T).choose T := by
      rw [show 3*T-T = 2*T by omega, pow_mul, one_pow,one_mul,
        show (2:ℝ)^2 = 4 by norm_num]
    _ ≤ ∑ i ∈ range (3*T+1), (1:ℝ)^i * 2^(3*T-i) * (3*T).choose i :=
      single_le_sum (f := fun i => (1:ℝ)^i * 2^(3*T-i) * (3*T).choose i)
        (fun _ _ => by positivity) (show T ∈ range (3*T+1) from mem_range.mpr (by omega))
    _ = _ := by
      rw [← add_pow, pow_mul, show ((1:ℝ)+2)^3 = 27 by norm_num]

private theorem pow_pad {k n : ℕ} (hx : 2 ≤ X) (hn : n ≤ X^k) :
    n + 1 ≤ X^(k+1) := by
  have h : 0 < X^k := Nat.pow_pos (by omega)
  have hb := Nat.mul_le_mul_left (X^k) hx
  rw [pow_succ]
  omega

theorem ceil_length (hx : 2 ≤ X) (hl : lam ≤ X) : ⌈lam*X⌉₊ ≤ X^3 := by
  have hp : lam*X ≤ ((X^2:ℕ):ℝ) := by
    push_cast
    rw [sq]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  exact (Nat.ceil_le.mpr hp).trans (le_trans (Nat.le_succ _) (pow_pad hx le_rfl))

private theorem overhead_power (hx : 2 ≤ X) (ht : T ≤ X) (hr : r ≤ X^3) :
    overhead T L (r^3) ≤ (X^12)^(slots T L + 1) := by
  have h₁ : r^3-1 ≤ X^9 := by
    have h := Nat.pow_le_pow_left hr 3
    rw [← pow_mul] at h
    exact le_trans (Nat.sub_le _ _) h
  have h₂ : T^2*(r^3-1) ≤ X^11 := by
    rw [show 11 = 2+9 by decide,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) h₁
  have h₃ : T*(r^3-1) ≤ X^11 := by
    refine le_trans (Nat.mul_le_mul_right _ (show T ≤ X^2 from ?_)) ?_
    · exact ht.trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega))
    · rw [show 11 = 2+9 by decide,pow_add]
      exact Nat.mul_le_mul_left _ h₁
  unfold overhead
  rw [pow_succ' _ (slots T L),Nat.add_comm 1 (T*(r^3-1))]
  exact Nat.mul_le_mul (pow_pad hx h₂) (Nat.pow_le_pow_left (pow_pad hx h₃) _)

theorem length_lower (hx : 2 ≤ X) (hl : 4 ≤ (X:ℝ)^((1:ℝ)/50)) :
    (X:ℝ)^((1:ℝ)/50)/2 ≤ ((factorCut X - 1:ℕ):ℝ) := by
  have hp : 1 ≤ factorCut X := factorCut_pos (by omega)
  have hu : (X:ℝ)^((1:ℝ)/50) < (factorCut X:ℝ)+1 := Nat.lt_floor_add_one _
  rw [Nat.cast_sub hp,Nat.cast_one]
  linarith

private theorem slots_bound (hx : 2 ≤ X) (ht : T ≤ X)
    (hl : (X:ℝ)^((1:ℝ)/50)/2 ≤ (L:ℝ)) :
    ((slots T L:ℝ)+1) ≤ 18 * (X:ℝ)^(0.98:ℝ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ := zero_lt_one.trans_le hx'
  have hp : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hnat : slots T L * L ≤ 8*X+L :=
    (Nat.div_mul_le_self _ _).trans ((Nat.sub_le _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 ht) _))
  have hs : (slots T L:ℝ) * L ≤ 8 * (X:ℝ) + L := by exact_mod_cast hnat
  have hb : 8 * (X:ℝ) ≤ 16 * (X:ℝ)^(0.98:ℝ) * L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity :
      0 ≤ 16 * (X:ℝ)^(0.98:ℝ)))
    have h : (X:ℝ)^(0.98:ℝ) * (X:ℝ)^((1:ℝ)/50) = X := by
      rw [← rpow_add hx₀, show (0.98:ℝ) + 1/50 = 1 by norm_num, rpow_one]
    linarith
  have hu : (slots T L:ℝ) ≤ 16 * (X:ℝ)^(0.98:ℝ) + 1 :=
    (mul_le_mul_iff_left₀ hp).mp (by linarith)
  linarith [one_le_rpow hx' (by norm_num : (0:ℝ) ≤ 0.98)]

private theorem log_small {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 200 * x^(0.01:ℝ) := by
  have h₂ : (1/2:ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have hl := log_le_sub_one_of_pos (rpow_pos_of_pos hx (0.01:ℝ))
  rw [log_rpow hx] at hl
  rw [logb,div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  calc
    _ ≤ 200 * x^(0.01:ℝ) * (1/2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem overhead_le (hx : 2 ≤ X) (ht : T ≤ X) (hr : r ≤ X^3)
    (hl : 4 ≤ (X:ℝ)^((1:ℝ)/50)) :
    (overhead T (factorCut X - 1) (r^3):ℝ) ≤ (2:ℝ)^(43200 * (X:ℝ)^(0.99:ℝ)) := by
  have hx₀ : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  let L := factorCut X - 1
  have hs := slots_bound hx ht (length_lower hx hl)
  have hb : (overhead T L (r^3):ℝ) ≤ ((X:ℝ)^12)^(slots T L + 1) := by
    exact_mod_cast overhead_power hx ht hr
  refine hb.trans ?_
  rw [← logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity),logb_pow,logb_pow]
  push_cast
  calc
    _ ≤ (18 * (X:ℝ)^(0.98:ℝ)) * (12 * (200 * (X:ℝ)^(0.01:ℝ))) := by
      have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      exact mul_le_mul hs (mul_le_mul_of_nonneg_left (log_small hx₀) (by norm_num))
        (mul_nonneg (by norm_num) (logb_nonneg (by norm_num) hx')) (by positivity)
    _ = 43200 * ((X:ℝ)^(0.98:ℝ) * (X:ℝ)^(0.01:ℝ)) := by ring
    _ = _ := by rw [← rpow_add hx₀,show (0.98:ℝ) + 0.01 = 0.99 by norm_num]

/-- Finite inequality for the full numerical bound. -/
theorem fixedBound_le (hx : 2 ≤ X) (he : 0 < η) (he' : η ≤ 1)
    (hr : r ≤ X^3) (hl : 4 ≤ (X:ℝ)^((1:ℝ)/50)) :
    (fixedBound X r η:ℝ) ≤ (2:ℝ)^
      (43200 * (X:ℝ)^(0.99:ℝ) + logb 2 (27/4) * η * X) := by
  let t := ⌊η * X⌋₊
  have ht : (t:ℝ) ≤ η * X := Nat.floor_le (by positivity)
  have ht' : t ≤ X := Nat.cast_le.mp (ht.trans
    (mul_le_of_le_one_left (by positivity) he'))
  have hb : ((3*t).choose t:ℝ) ≤ (2:ℝ)^(logb 2 (27/4) * η * X) := by
    refine (binomial_le t).trans ?_
    rw [← logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity),logb_pow,
      mul_comm (t:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (logb_nonneg (by norm_num) (by norm_num))
  change ((overhead t (factorCut X - 1) (r^3) * (3*t).choose t:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul, rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (overhead_le hx ht' hr hl) hb (by positivity) (by positivity)

theorem three_gap : logb 2 (27/4) < 3 := by
  rw [logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by norm_num)]
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
  norm_num

/-- A single scale threshold works for all r up to X³ and every fixed
positive error in the exponent. -/
theorem eventually_fixedBound (he : 0 < η) (he' : η ≤ 1) (hep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ r ≤ X^3,
      (fixedBound X r η:ℝ) ≤ (2:ℝ)^((logb 2 (27/4) + ε) * η * X) := by
  have h₁ : Tendsto (fun X : ℕ => (X:ℝ)^((1:ℝ)/50)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun X : ℕ => (X:ℝ)^(0.01:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.01)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, h₁.eventually (eventually_ge_atTop 4),
    h₂.eventually (eventually_ge_atTop (43200 / (ε * η)))] with X hx hL hsmall
  intro r hr
  refine (fixedBound_le hx he he' hr hL).trans ?_
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have hx₀ : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hs := (div_le_iff₀' (mul_pos hep he)).mp hsmall
  have h := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (X:ℝ)^(0.99:ℝ))
  rw [mul_assoc (ε*η),← rpow_add hx₀,show (0.01:ℝ) + 0.99 = 1 by norm_num,rpow_one] at h
  linarith

/-- All numerical hypotheses for the finite chain and projection estimates. -/
structure WidthScale (X r : ℕ) (η : ℝ) : Prop where
  eta_pos : 0 < η
  eta_le : η ≤ 1
  short : (32/η)^5 ≤ (X:ℝ)
  rect : 0 < r
  length_pos : 0 < factorCut X - 1
  size : (fixedBound X r η:ℝ) ≤ (2:ℝ)^(3 * η * X)

theorem eventually_widthScale (he : 0 < η) (he' : η ≤ 1) (hlam : 0 < lam) :
    ∀ᶠ X : ℕ in atTop, WidthScale X ⌈lam * X⌉₊ η := by
  have h₁ : Tendsto (fun X : ℕ => (X:ℝ)^((1:ℝ)/50)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,h₁.eventually (eventually_ge_atTop 4),
    h₂.eventually (eventually_ge_atTop ((32/η)^5)),h₂.eventually (eventually_ge_atTop lam),
    eventually_fixedBound he he' (sub_pos.mpr three_gap)] with X hx hL ht hr hb
  have hx₀ : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl := length_lower hx hL
  refine ⟨he,he',ht,Nat.ceil_pos.mpr (mul_pos hlam hx₀),?_,?_⟩
  · exact Nat.cast_pos.mp (by linarith : (0:ℝ) < ((factorCut X - 1:ℕ):ℝ))
  · have h := hb _ (ceil_length hx hr)
    rw [show logb 2 (27/4) + (3 - logb 2 (27/4)) = 3 by ring] at h
    exact h

end
end CarrierCount

#print axioms CarrierCount.binomial_le
#print axioms CarrierCount.fixedBound_le
#print axioms CarrierCount.eventually_fixedBound
#print axioms CarrierCount.eventually_widthScale