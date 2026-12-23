import SumsetModerateSetting

/-!
# Window lengths from a path cost

A scale y obtained by one or two eligible bands satisfies
d ≤ 10^12 y h^4. Together with Ψ ≤ h^8, this gives a minimum
length at least d^.9 on taking the integer quotient y/(4Ψ).
The separate weighted estimate on dΨ accounts for both the primary
and secondary padding losses. The common upper length and the
active-mass cutoff use the same κ and primary band count.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

def padCost : ℝ := 10^14

theorem padCost_pos : 0 < padCost := by unfold padCost; positivity

variable {s : Setting} {h u y g m Z A : ℕ}

theorem pad_scale (hh : (h : ℝ) ≤ (s.d : ℝ)^(1/10^10 : ℝ))
    (hu : u ≤ h^8) (hy : s.d ≤ 10^12*y*h^4) :
    8*(u : ℝ)*(s.d : ℝ)^(0.9 : ℝ) ≤ y := by
  have hd := s.di
  have hd' := Nat.cast_pos (α := ℝ) |>.mpr s.dpos
  have h₁ : (s.d : ℝ) ≤ 10^12*y*(h : ℝ)^4 := by exact_mod_cast hy
  have h₂ : (u : ℝ) ≤ (h : ℝ)^8 := by exact_mod_cast hu
  have h₃ : 8*(10 : ℝ)^12 ≤ (s.d : ℝ)^(0.01 : ℝ) :=
    le_trans (by norm_num) s.power
  have h₄ := pow_le_pow_left₀ (Nat.cast_nonneg h) hh 12
  have he : 8*(10 : ℝ)^12 * (h : ℝ)^12 * (s.d : ℝ)^(0.9 : ℝ) ≤ s.d := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul h₃ h₄ (by positivity) (by positivity))
      (by positivity : 0 ≤ (s.d : ℝ)^(0.9 : ℝ))).trans
    rw [← Real.rpow_mul_natCast hd'.le, ← Real.rpow_add hd', ← Real.rpow_add hd']
    simpa using Real.rpow_le_rpow_of_exponent_le hd
      (by norm_num : (0.01 : ℝ) + (1/10^10)*((12 : ℕ) : ℝ) + 0.9 ≤ 1)
  apply le_of_mul_le_mul_right _ hd'
  calc
    _ ≤ 8*(h : ℝ)^8*(s.d : ℝ)^(0.9 : ℝ) * (10^12*y*(h : ℝ)^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (by positivity)) h₁ hd'.le (by positivity)
    _ = (y : ℝ) * (8*(10 : ℝ)^12 * (h : ℝ)^12 * (s.d : ℝ)^(0.9 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg y)

theorem pad_floor (s : Setting) (hu : 0 < u)
    (hy : 8*(u : ℝ)*(s.d : ℝ)^(0.9 : ℝ) ≤ y) :
    4*u ≤ y ∧ (s.d : ℝ)^(0.9 : ℝ) ≤ (y/(4*u) : ℕ) ∧
      y ≤ 8*u*(y/(4*u)) := by
  have h₁ := Real.one_le_rpow s.di (by norm_num : (0 : ℝ) ≤ 0.9)
  have h₂ : 8*u ≤ y := by
    exact_mod_cast (le_mul_of_one_le_right (by positivity : 0 ≤ 8*(u : ℝ)) h₁).trans hy
  have hm := Nat.mod_lt y (show 0 < 4*u by omega)
  have he := Nat.mod_add_div y (4*u)
  have hp : 0 < y/(4*u) := Nat.div_pos (by omega) (by omega)
  have hh := Nat.le_mul_of_pos_right (4*u) hp
  have hl : y ≤ 8*u*(y/(4*u)) := by
    rw [show 8*u = 2*(4*u) by ring,Nat.mul_assoc]
    omega
  refine ⟨by omega, ?_, hl⟩
  have hr : (y : ℝ) ≤ 8*(u : ℝ)*(y/(4*u) : ℕ) := by exact_mod_cast hl
  exact le_of_mul_le_mul_left (hy.trans hr) (by positivity)

/-- The data for one lower window length r = ⌊y/(4Ψ)⌋. -/
structure Padding (s : Setting) (g Z y u : ℕ) : Prop where
  fits : 4*u ≤ y
  lower : (s.d : ℝ)^(0.09 : ℝ) ≤ (y/(4*u) : ℕ)
  upper : y/(4*u) ≤ g
  loss : Padded s.d (y/(4*u)) Z s.p.κ padCost

theorem padding_of_cost (hu : 0 < u) (hyg : y ≤ g)
    (hy : 8*(u : ℝ)*(s.d : ℝ)^(0.9 : ℝ) ≤ y)
    (hc : (s.d : ℝ)*u ≤ 10^12*y*(1+(Z : ℝ))^6*(2 : ℝ)^(8*s.p.κ*Z)) :
    Padding s g Z y u := by
  obtain ⟨hf,hl,hm⟩ := pad_floor s hu hy
  refine ⟨hf, (Real.rpow_le_rpow_of_exponent_le s.di (by norm_num)).trans hl,
    (Nat.div_le_self _ _).trans hyg, ?_⟩
  let r := y/(4*u)
  have hr : (0 : ℝ) < r := lt_of_lt_of_le
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le s.di) _) hl
  have h₁ : (y : ℝ) ≤ 8*(u : ℝ)*(r : ℝ) := by exact_mod_cast hm
  have hκ := s.p.κpos
  let A := (1+(Z : ℝ))^6*(2 : ℝ)^(8*s.p.κ*Z)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    (Real.one_le_rpow (by norm_num) (by positivity))
  have hA' := zero_le_one.trans hA
  unfold Padded
  rw [mul_assoc]
  change max 1 ((s.d : ℝ)/r) ≤ padCost*A
  apply max_le (one_le_mul_of_one_le_of_one_le (by unfold padCost; norm_num) hA)
  rw [div_le_iff₀ hr]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hu : (0 : ℝ) < u)
  rw [mul_assoc] at hc
  apply hc.trans
  calc
    _ ≤ 10^12*(8*(u : ℝ)*r)*A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hA'
    _ = (8*(10 : ℝ)^12)*(A*r*u) := by ring
    _ ≤ padCost*(A*r*u) := mul_le_mul_of_nonneg_right
      (by unfold padCost; norm_num) (by positivity)
    _ = _ := by ring

namespace Setting

def limit (s : Setting) (g m : ℕ) := ⌊s.p.κ*g*(s.k+(m : ℝ))⌋₊

theorem limit_floor (s : Setting) (g m : ℕ) :
    (s.limit g m : ℝ) ≤ s.p.κ*g*(s.k+(m : ℝ)) := by
  have := s.p.κpos
  exact Nat.floor_le (by positivity)

theorem limit_lower (s : Setting) (g m : ℕ) : g ≤ s.limit g m := by
  have h₁ := mul_le_mul_of_nonneg_right s.reach (Nat.cast_nonneg g)
  have h₂ := mul_nonneg s.p.κpos.le (mul_nonneg (Nat.cast_nonneg g) (Nat.cast_nonneg m))
  apply Nat.le_floor
  linarith only [h₁,h₂]

theorem limit_upper (hg : g ≤ s.d) (hm : m ≤ s.d) : s.limit g m ≤ s.d^2 := by
  have hκ : s.p.κ ≤ 1/2 := by linarith only [s.p.small, xi_le_one s.S.θ]
  have h₁ := mul_le_mul hκ (Nat.cast_le.mpr hg) (Nat.cast_nonneg g) (by norm_num)
  have h₂ := add_le_add (Nat.cast_le.mpr s.kd : (s.k : ℝ) ≤ s.d) (Nat.cast_le.mpr hm)
  apply (Nat.cast_le (α := ℝ)).mp
  apply (s.limit_floor g m).trans
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  push_cast
  ring

theorem light_limit (ha : 100*(A : ℝ) ≤ s.p.κ*g*m) : A ≤ s.limit g m / 2 := by
  rw [Nat.le_div_iff_mul_le (by decide)]
  apply Nat.le_floor
  push_cast
  have h₁ := mul_nonneg s.p.κpos.le (mul_nonneg (Nat.cast_nonneg g) (Nat.cast_nonneg s.k))
  linarith only [ha,h₁,Nat.cast_nonneg (α := ℝ) A]

end Setting

#print axioms pad_scale
#print axioms pad_floor
#print axioms padding_of_cost
#print axioms Setting.limit_lower
#print axioms Setting.limit_upper
#print axioms Setting.light_limit
end SumsetModerate

/-!
## The two path-cost bounds for padding

For a primary leaf the charge may contain a fourth power of the
persistent order size plus one. Its remaining exponent is bounded
using the extra free part. For a secondary leaf the two eligible
scales are composed and only the size of the additional persistent
order is needed. Both conclusions use the same numerical constant.
-/

namespace SumsetModerate

variable {s : Setting} {h u y g m n Z A e : ℕ}

private theorem padding_binary (hh : (h : ℝ) ≤ (s.d : ℝ)^(1/10^10 : ℝ))
    (hu : 0 < u) (hyg : y ≤ g) (hp : u ≤ h^8) (hy : s.d ≤ 10^12*y*h^4)
    (hc : s.d*u ≤ 10^12*y*(1+Z)^6*2^(4*e)) (he : (e : ℝ) ≤ 2*s.p.κ*Z) :
    Padding s g Z y u := by
  apply padding_of_cost hu hyg (pad_scale hh hp hy)
  have ht : (s.d : ℝ)*u ≤ 10^12*y*(1+(Z : ℝ))^6*(2 : ℝ)^(4*e : ℕ) := by
    exact_mod_cast hc
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [he]

theorem primary_growth (hg : s.d ≤ 10^6*g*m^2) (hm : m ≤ h) (hp : 0 < h) :
    s.d ≤ 10^12*g*h^4 :=
  hg.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
    ((Nat.pow_le_pow_left hm 2).trans (Nat.pow_le_pow_right hp (by decide))))

theorem primary_padding (hg : s.d ≤ 10^6*g*m^2)
    (hh : (h : ℝ) ≤ (s.d : ℝ)^(1/10^10 : ℝ))
    (hm : m ≤ A) (ha : A+1 ≤ h) (hz : A+1 ≤ Z)
    (hu : 0 < u) (hp : u ≤ h^8) (hb : u ≤ ((A+1)*2^e)^4)
    (he : (e : ℝ) ≤ 2*s.p.κ*Z) : Padding s g Z g u := by
  refine padding_binary hh hu le_rfl hp (primary_growth hg (by omega) (by omega)) ?_ he
  have h₁ : s.d ≤ 10^12*g*(1+Z)^2 := hg.trans <|
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
      (Nat.pow_le_pow_left (by omega) 2)
  have h₂ : u ≤ ((1+Z)*2^e)^4 := hb.trans <|
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) 4
  apply (Nat.mul_le_mul h₁ h₂).trans_eq
  rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm e 4]
  ring

private theorem two_scales {x : ℕ} (hg : s.d ≤ 10^6*g*m^2) (hy : g ≤ 10^6*y*n^2)
    (hm : m ≤ x) (hn : n ≤ x) : s.d ≤ 10^12*y*x^4 := by
  have h₁ : s.d ≤ 10^6*(10^6*y*x^2)*x^2 := hg.trans <|
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (hy.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)))) (Nat.pow_le_pow_left hm 2)
  exact h₁.trans_eq (by ring)

theorem secondary_padding (hg : s.d ≤ 10^6*g*m^2) (hy : g ≤ 10^6*y*n^2)
    (hh : (h : ℝ) ≤ (s.d : ℝ)^(1/10^10 : ℝ))
    (hm : m ≤ h) (hn : n ≤ h) (hm' : m ≤ Z) (hn' : n ≤ Z)
    (hu : 0 < u) (hyg : y ≤ g) (hp : u ≤ h^8) (hb : u ≤ (2^e)^4)
    (he : (e : ℝ) ≤ 2*s.p.κ*Z) : Padding s g Z y u := by
  refine padding_binary hh hu hyg hp (two_scales hg hy hm hn) ?_ he
  have h₁ : s.d ≤ 10^12*y*(1+Z)^6 :=
    (two_scales hg hy (x := 1+Z) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  apply Nat.mul_le_mul h₁
  rwa [Nat.mul_comm 4 e, pow_mul]

#print axioms primary_padding
#print axioms secondary_padding
end SumsetModerate
