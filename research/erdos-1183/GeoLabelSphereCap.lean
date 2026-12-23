import GeoLabelSphere

/-!
# Pointwise size of a norm label

An explicit alphabet of size 2^(D+2 log₂ q) covers every norm
label. Its bit exponent is at most 10 ℓ^0.995. For all visible
indices and sufficiently large m this exponent is at most m.
No growth restriction on the site is used.
-/

set_option autoImplicit false

namespace GeoLabel

open Filter Finset Real

noncomputable section

def sphereBits (ℓ : ℕ) := dim ℓ + 2 * depth ℓ

theorem sphere_lt (ℓ n : ℕ) :
    sphere ℓ n < 2^sphereBits ℓ := by
  let y := Y (D:=dim ℓ) (grid ℓ) (coeff ℓ) (radix ℓ) n 0 0
  have h (t : Fin (dim ℓ)) : (y t)^2 ≤ 1 :=
    by nlinarith only [show -(1/2) ≤ y t from (center_mem _).1,
      show y t < 1/2 from (center_mem _).2]
  have hs : energy y ≤ dim ℓ := by
    have he := sum_le_sum (s:=univ) (fun t _ => h t)
    simpa [energy] using he
  have hD : (dim ℓ:ℝ) < 2^dim ℓ := by
    exact_mod_cast (Nat.lt_two_pow_self : dim ℓ < 2^dim ℓ)
  have hn : 0 ≤ (radix ℓ)^2 * energy y :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hq := zero_lt_one.trans_le (one_le_radix ℓ)
  apply (Nat.floor_lt hn).mpr
  apply (mul_lt_mul_of_pos_left (hs.trans_lt hD) (pow_pos hq 2)).trans_eq
  rw [sphereBits, Nat.cast_pow, Nat.cast_ofNat, pow_add, Nat.mul_comm 2,
    pow_mul, radix, mul_comm]

theorem dim_bound {ℓ : ℕ} (hl : 1 ≤ ℓ) :
    (dim ℓ:ℝ) ≤ 2 * (ℓ:ℝ)^(0.005:ℝ) := by
  have h₁ : (dim ℓ:ℝ) < (ℓ:ℝ)^(0.005:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₂ := one_le_rpow (by exact_mod_cast hl : 1 ≤ (ℓ:ℝ)) (by norm_num : (0:ℝ) ≤ 0.005)
  linarith only [h₁, h₂]

theorem depth_bound {ℓ : ℕ} (hl : 1 ≤ ℓ) :
    (depth ℓ:ℝ) ≤ 4 * (ℓ:ℝ)^(0.995:ℝ) := by
  have h : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hl
  have hp := zero_lt_one.trans_le h
  have hD : 0 < (dim ℓ:ℝ) := by exact_mod_cast dim_pos hl
  have hr : (ℓ:ℝ)^(0.005:ℝ) ≤ dim ℓ := Nat.le_ceil _
  have he : 3 * (ℓ:ℝ) / dim ℓ ≤ 3 * (ℓ:ℝ)^(0.995:ℝ) := by
    rw [div_le_iff₀ hD]
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity))
    rw [mul_assoc, ← rpow_add hp, show (0.995:ℝ)+0.005 = 1 by norm_num, rpow_one]
  have hh : (depth ℓ:ℝ) < 3 * (ℓ:ℝ) / dim ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [hh, he, one_le_rpow h (by norm_num : (0:ℝ) ≤ 0.995)]

theorem sphere_bits_le {ℓ : ℕ} (hl : 1 ≤ ℓ) :
    (sphereBits ℓ:ℝ) ≤ 10 * (ℓ:ℝ)^(0.995:ℝ) := by
  have h := rpow_le_rpow_of_exponent_le (by exact_mod_cast hl : 1 ≤ (ℓ:ℝ))
    (by norm_num : (0.005:ℝ) ≤ 0.995)
  unfold sphereBits
  push_cast
  linarith only [h, depth_bound hl, dim_bound hl]

theorem eventually_sphere_cap : ∀ᶠ m : ℕ in atTop, ∀ ℓ n : ℕ,
    1 ≤ ℓ → (ℓ:ℝ) ≤ (m:ℝ)^(1.001:ℝ) → sphere ℓ n < 2^m := by
  have hlim : Tendsto (fun m : ℕ => (m:ℝ)^(0.004005:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.004005)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (eventually_ge_atTop 10)]
    with m hm he ℓ n hl hu
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  apply (sphere_lt ℓ n).trans_le
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have h' := mul_le_mul he (rpow_le_rpow (Nat.cast_nonneg ℓ) hu
    (by norm_num : (0:ℝ) ≤ 0.995)) (by positivity) (by positivity)
  rw [← rpow_mul hp.le, ← rpow_add hp, show (0.004005:ℝ) + 1.001*0.995 = 1 by norm_num,
    rpow_one] at h'
  exact_mod_cast (sphere_bits_le hl).trans h'

#print axioms sphere_lt
#print axioms sphere_bits_le
#print axioms eventually_sphere_cap

end
end GeoLabel
