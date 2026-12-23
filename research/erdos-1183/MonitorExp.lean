import MonitorExpDefs
import StageRawRates

/-!
# Scaling the prior mass and blocking bound

The unused r bits pay for every power of m in the transition.
The list length m² permits at most m¹² choices of four class slots.
-/

set_option autoImplicit false
open Filter Real
open LocalDeletion.Marker.Scale (dominate)
noncomputable section
namespace MonitorExp

theorem M_pos (m : ℕ) (Γ : ℝ) : 0 < M m Γ :=
  rpow_pos_of_pos (by norm_num) _

theorem A_one (m : ℕ) : 1 ≤ A m :=
  one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (rpow_nonneg (Nat.cast_nonneg m) _))

theorem r_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ r m :=
  one_le_rpow (by exact_mod_cast hm) (by norm_num)

theorem H_threshold {m : ℕ} (hm : 1 ≤ m) : 16 ≤ H m := by
  have h := r_one hm
  calc
    (16:ℝ) = (2:ℝ) ^ ((4:ℕ) : ℝ) := by rw [rpow_natCast]; norm_num
    _ ≤ H m := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)

theorem atom_eq (m : ℕ) (Γ : ℝ) : M m Γ * A m = (2:ℝ) ^ (Γ + 3 * r m) := by
  rw [M,A,← rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

theorem scale {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C * (m:ℝ)^a ≤ (m:ℝ)^b := by
  have hh := dominate hab C zero_lt_one
  simpa only [one_mul] using tendsto_natCast_atTop_atTop.eventually hh

theorem absorb {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C * (m:ℝ)^a ≤ (1/2) * (m:ℝ)^b :=
  tendsto_natCast_atTop_atTop.eventually (dominate hab C (by norm_num))

theorem polynomial (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2 * (m:ℝ)^k ≤ (2:ℝ) ^ r m := by
  obtain ⟨N,hN⟩ := StageRaw.eventually_decay k (by norm_num : (0:ℝ)<0.975)
    zero_lt_one (by norm_num : (0:ℝ)<1/2)
  filter_upwards [eventually_ge_atTop N] with m hm
  have h := hN m hm
  rw [one_mul, rpow_neg (by norm_num : (0:ℝ)≤2), ← div_eq_mul_inv, div_le_iff₀
    (by positivity)] at h
  unfold r
  linarith only [h]

theorem total_bound {m : ℕ} (hm : 1 ≤ m) (hp : 2 * (m:ℝ) ≤ (2:ℝ) ^ r m) (Γ : ℝ) :
    M m Γ * (1 + (m:ℝ) * H m) ≤ (2:ℝ) ^ (Γ + 8 * r m) := by
  have hH := H_threshold hm
  have hh : 1 ≤ (m:ℝ) * H m :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (by linarith)
  calc
    _ ≤ M m Γ * ((2 * m) * H m) := mul_le_mul_of_nonneg_left
      (by linarith only [hh]) (M_pos m Γ).le
    _ ≤ M m Γ * ((2:ℝ) ^ r m * H m) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp (by linarith)) (M_pos m Γ).le
    _ = _ := by
      rw [M,H,← rpow_add (by norm_num : (0:ℝ)<2),← rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      ring

theorem blocked_bound {m : ℕ} {C : ℝ} (hm : 1 ≤ m) (hC : 1 ≤ C)
    (hp : 2 * (m:ℝ)^12 ≤ (2:ℝ) ^ r m)
    (hc : C * (m:ℝ) ^ (0.8:ℝ) ≤ r m) :
    ((t m : ℝ) + ((t m : ℝ) * m)^4 * (2:ℝ) ^ (C * (m:ℝ) ^ (0.8:ℝ))) * A m ≤
      H m / 2 := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h1 : (t m : ℝ) ≤ (m:ℝ)^12 := by
    rw [t,Nat.cast_pow]
    exact pow_le_pow_right₀ h (by decide)
  have h2 : ((t m : ℝ) * m)^4 = (m:ℝ)^12 := by rw [t,Nat.cast_pow]; ring
  have hc' := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hc
  have hp' : 1 ≤ (2:ℝ) ^ (C * (m:ℝ) ^ (0.8:ℝ)) :=
    one_le_rpow (by norm_num) (mul_nonneg (by linarith) (by positivity))
  have h3 := le_mul_of_one_le_right (show 0 ≤ (m:ℝ)^12 by positivity) hp'
  have hr := r_one hm
  rw [h2,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (2 * (m:ℝ)^12 * (2:ℝ) ^ (C * (m:ℝ) ^ (0.8:ℝ))) * A m * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h1,h3])
        (zero_le_one.trans (A_one m))) (by norm_num)
    _ ≤ ((2:ℝ) ^ r m * (2:ℝ) ^ r m) * A m * (2:ℝ) ^ (1:ℝ) := by
      rw [rpow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hp hc' (by positivity) (by positivity))
        (zero_le_one.trans (A_one m))) (by norm_num)
    _ ≤ H m := by
      unfold A H
      simp only [← rpow_add (by norm_num : (0:ℝ)<2)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hr])

#print axioms blocked_bound
#print axioms polynomial
#print axioms total_bound



/-!
# List charges through one site

The number of potential anchors grows at most exponentially in m.
After collecting all polynomial and exponential factors together,
the saving from the lists is a power of two with exponent at most
the negative of m raised to the power 2.9.
-/


theorem header_bound {C : ℝ} {m : ℕ} (hm : 1 ≤ m) (hC : 1 ≤ C) :
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) * m * (2:ℝ) ^ (C * m) * m * 2 *
      ((2:ℝ) ^ (C * m) + 1) ≤ (2:ℝ) ^ (7*C*m) := by
  let z := (2:ℝ) ^ (C * m)
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hc : (m:ℝ) ≤ C * m := le_mul_of_one_le_left (Nat.cast_nonneg _) hC
  have hz : 2 ≤ z := by
    refine (rpow_one (2:ℝ)).symm.le.trans ?_
    exact rpow_le_rpow_of_exponent_le (by norm_num) (hh.trans hc)
  have hzm : (m:ℝ) ≤ z := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hc)
    rw [rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self : m<2^m).le
  have hz' : 0 ≤ z := by linarith
  have hp : (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) ≤ z := by
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le hh (by norm_num : (0.28:ℝ)≤1)).trans_eq (rpow_one _))
      (by linarith)
  have hadd : z+1 ≤ z*z := by nlinarith only [hz]
  calc
    _ ≤ z*z*z*z*z*(z*z) := by
      apply mul_le_mul _ hadd (by positivity) (by positivity)
      apply mul_le_mul _ hz (by norm_num) (by positivity)
      apply mul_le_mul _ hzm (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hz'
      exact mul_le_mul hp hzm (Nat.cast_nonneg _) hz'
    _ = z^7 := by ring
    _ = (2:ℝ) ^ (7*C*m) := by
      unfold z
      rw [← rpow_mul_natCast (by norm_num : (0:ℝ)≤2),Nat.cast_ofNat]
      congr 1
      ring

theorem list_saving {m : ℕ} (hm : 1 ≤ m) :
    (32 / H m) ^ t m ≤ (2:ℝ) ^ (-((m:ℝ) ^ (2.975:ℝ))) := by
  have hr := r_one hm
  have h : (32:ℝ) = (2:ℝ) ^ (5:ℝ) := by
    calc
      _ = (2:ℝ)^((5:ℕ):ℝ) := by rw [rpow_natCast]; norm_num
      _ = _ := by norm_num
  have hb : 32 / H m ≤ (2:ℝ) ^ (-r m) := by
    rw [H,h,← rpow_sub (by norm_num : (0:ℝ)<2)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hr])
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine (pow_le_pow_left₀ (div_nonneg (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 16).trans (H_threshold hm))) hb (t m)).trans_eq ?_
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ)≤2), neg_mul, t, Nat.cast_pow, r,
    ← rpow_natCast (m:ℝ) 2, ← rpow_add hm', show (0.975:ℝ) + ((2:ℕ):ℝ) = 2.975 by norm_num]

theorem sheets_bound {C : ℝ} {m : ℕ} (hm : 1 ≤ m) (hC : 1 ≤ C)
    (hh : 7*C*m ≤ (1/2) * (m:ℝ) ^ (2.975:ℝ))
    (hs : (m:ℝ) ^ (2.9:ℝ) ≤ (1/2) * (m:ℝ) ^ (2.975:ℝ)) :
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) * m * (2:ℝ) ^ (C * m) * m * 2 *
      ((2:ℝ) ^ (C * m) + 1) * (32 / H m) ^ t m ≤ (2:ℝ) ^ (-((m:ℝ) ^ (2.9:ℝ))) := by
  have hd : 0 < H m := lt_of_lt_of_le (by norm_num) (H_threshold hm)
  refine (mul_le_mul (header_bound hm hC) (list_saving hm) (by positivity) (by positivity)).trans ?_
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hh,hs])

#print axioms sheets_bound


/-!
# Common cutoff for all incidence estimates

The scale is chosen before any of the pilot history is observed.
There is one cutoff for the ordinary rows, the lists, and the light
rows. The count of rows through four sites uses a natural exponential.
-/


theorem four_sites {m : ℕ} {C : ℝ} (hm : 1 ≤ m) (hC : 1 ≤ C) :
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) * (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) +
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) ≤ exp ((4*C) * (m:ℝ) ^ (0.30:ℝ)) := by
  let u := C * (m:ℝ) ^ (0.28:ℝ)
  let v := C * (m:ℝ) ^ (0.30:ℝ)
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu : 1 ≤ u := one_le_mul_of_one_le_of_one_le hC (one_le_rpow hh (by norm_num))
  have huv : u ≤ v := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hh (by norm_num)) (by linarith)
  have h2 : 1 ≤ (2:ℝ)^u := one_le_rpow (by norm_num) (by linarith)
  have h3 := le_mul_of_one_le_right (zero_le_one.trans h2) h2
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (2:ℝ) * ((2:ℝ) ^ u * (2:ℝ) ^ u) := by
      change (2:ℝ)^u * (2:ℝ)^u + (2:ℝ)^u ≤ _
      linarith only [h3]
    _ = (2:ℝ) ^ ((1:ℝ) + (u + u)) := by rw [rpow_add (by norm_num),rpow_one,rpow_add (by norm_num)]
    _ ≤ _ := by
      rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp,mul_assoc (4:ℝ)]
      change _ ≤ 4 * v
      refine (mul_le_of_le_one_left (by linarith : 0 ≤ (1:ℝ) + (u+u)) hl).trans ?_
      linarith

theorem bounds {C : ℝ} (hC : 1 ≤ C) : ∀ᶠ m : ℕ in atTop, Bounds C m := by
  filter_upwards [eventually_ge_atTop 1,polynomial 1,polynomial 12,
    scale (by norm_num : (0.8:ℝ)<0.975) C,
    scale (by norm_num : (0.28:ℝ)<0.975) C,
    absorb (by norm_num : (1:ℝ)<2.975) (7*C),
    absorb (by norm_num : (2.9:ℝ)<2.975) 1,
    absorb (by norm_num : (0.90:ℝ)<0.94) C,
    absorb (by norm_num : (0.91:ℝ)<0.94) 1] with m hm hp hq hc hd hs hl hu hv
  rw [pow_one] at hp
  rw [rpow_one] at hs
  rw [one_mul] at hl hv
  refine ⟨hm,A_one m,H_threshold hm,total_bound hm hp,atom_eq m,
    blocked_bound hm hC hq hc,?_,sheets_bound hm hC hs hl,?_,four_sites hm hC⟩
  · rw [A,← rpow_sub (by norm_num : (0:ℝ)<2)]
    have he : (m:ℝ) ^ (0.91:ℝ) ≤ r m :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by norm_num)
    change _ ≤ r m at hd
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd,he])
  · rw [← rpow_sub (by norm_num : (0:ℝ)<2)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu,hv])

#print axioms bounds
end MonitorExp
