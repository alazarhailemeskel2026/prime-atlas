import LongProgressionGains

/-!
# Scale inequalities in the long-interval case

The lower bound on a moving interval is L^(1/5). The three
factors from a possible new step, its support size and the original
mask are each at most L^(1/20), even at the lower dyadic endpoint. The same comparison controls the
extra displacement and every original progression step.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace LongProgression

variable {θ : Params} {k d M L s z r : ℕ} {T : Finset ℤ} {F : Factor} {a : ℤ}

def minimum (L : ℕ) : ℝ := (L:ℝ)^(0.2:ℝ)

theorem min_power (h : minimum L ≤ (r : ℝ)) : L ≤ r^5 := by
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg L) _) h 5
  rw [← Real.rpow_mul_natCast (by positivity),
    show (0.2:ℝ)*((5:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at hh
  exact_mod_cast hh

theorem small_power (hL : 0 < L) (h : (s:ℝ) ≤ (L:ℝ)^(0.0005:ℝ)) : s^25 ≤ L := by
  have h₀ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) h 25
  rw [← Real.rpow_mul_natCast (by positivity)] at h₁
  have h₂ := h₁.trans (Real.rpow_le_rpow_of_exponent_le h₀
    (by norm_num : (0.0005:ℝ)*((25:ℕ):ℝ) ≤ 1))
  rw [Real.rpow_one] at h₂
  exact_mod_cast h₂

theorem power_bounds (hd : 0 < d) (hm : M ≤ k) (hk : k ≤ s)
    (h₁ : d^25 < 2*L) (h₂ : (s:ℝ) ≤ (L:ℝ)^(0.0005:ℝ))
    (h₃ : (z:ℝ) ≤ (L:ℝ)^(0.0005:ℝ)) (hr : minimum L ≤ r) :
    d ≤ r ∧ k*d ≤ r ∧ M*d ≤ L ∧ z*(M*d) ≤ r := by
  have hl : 0 < L := by omega
  let x := max s (max z d)
  have hS : s ≤ x := le_max_left _ _
  have hZ : z ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hD : d ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  have hK := hk.trans hS
  have hM := hm.trans hK
  have hX := hd.trans_le hD
  have h₂' := small_power hl h₂
  have h₃' := small_power hl h₃
  have hx : x^25 < 2*L := by
    have : x = s ∨ x = z ∨ x = d := by unfold x; omega
    rcases this with h | h | h <;> rw [h] <;> omega
  have hx' : x^20 ≤ L := by
    rcases eq_or_ne x 1 with h | h
    · rw [h,one_pow]; exact hl
    have hy : 2 ≤ x^5 := le_trans (by omega : 2 ≤ x) (Nat.le_self_pow (by decide) _)
    have hz := Nat.mul_le_mul_right (x^20) hy
    rw [← pow_add,show (5:ℕ)+20=25 by decide] at hz
    omega
  have hv : x^4 ≤ r := by
    have hv' : (x^4)^5 ≤ r^5 := by rw [← pow_mul]; exact hx'.trans (min_power hr)
    by_contra! h
    exact hv'.not_gt (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0))
  have hsq : x*x ≤ x^4 := by rw [← sq]; exact Nat.pow_le_pow_right hX (by decide)
  refine ⟨hD.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hv),
    (Nat.mul_le_mul hK hD).trans (hsq.trans hv),
    (Nat.mul_le_mul hM hD).trans (hsq.trans
      ((Nat.pow_le_pow_right hX (by decide : 4 ≤ 20)).trans hx')), ?_⟩
  refine (Nat.mul_le_mul hZ (Nat.mul_le_mul hM hD)).trans ?_
  rw [show x*(x*x) = x^3 by ring]
  exact (Nat.pow_le_pow_right hX (by decide : 3 ≤ 4)).trans hv

theorem step_bounds (ht : Run T k a d) (hm : M ≤ k)
    (h₁ : d^25 < 2*L) (h₂ : (T.card:ℝ) ≤ (L:ℝ)^(0.0005:ℝ))
    (h₃ : (F.z:ℝ) ≤ (L:ℝ)^(0.0005:ℝ))
    {u : Offer} (hu : Wins u θ M F T a k d) (hr : minimum L ≤ r) :
    |u.η| ≤ r ∧ (u.b < F.z → 2000*deficit F.H ≤ u.b ∧ F.d < 2*L ∧ F.z*F.d ≤ r) := by
  obtain ⟨_,he,hL,hspan⟩ := power_bounds ht.1 hm ht.card h₁ h₂ h₃ hr
  refine ⟨hu.small.trans (by exact_mod_cast he),?_⟩
  intro h
  obtain ⟨hs,hd⟩ := hu.group h
  have hl : 0 < L := by omega
  exact ⟨hs, hd.trans_lt (by omega), (Nat.mul_le_mul_left _ hd).trans hspan⟩

#print axioms power_bounds
#print axioms step_bounds
end LongProgression
