import CarrierCountCost
import MaskInductionModerate

/-!
# Bounded steps in the progression estimate

A deterministic bound on the candidate size and the probability of a
single masked rank give the estimate for all bounded windows. The cost
model from the progression tests provides the individual probabilities.
Only the unweighted part uses cleanliness.
-/

set_option autoImplicit false
open Finset PilotTransfer CarrierCount
open scoped Classical
noncomputable section

namespace MaskInduction

variable {A : DefectSystem} {Λ : Finset ℕ} {P : Profile} {T : Finset ℤ}
    {d d₀ : ℕ} {a : ℤ} {u v : ℝ} {I : Window} {g : ℤ → ℝ}

theorem mean_le_product (hp : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (I : Window)
    (T : Finset ℤ) (b : Bool) :
    I.mean P T b ≤ (2:ℝ)^(I.n-1) * ∑ x ∈ I.points, maskProduct P T b x := by
  let f := fun x w => if masked T b w x then (1:ℝ) else 0
  have he (w : Signs) : (maskMax T I.l I.n b w:ℝ) ≤
      (2:ℝ)^(I.n-1) * ∑ x ∈ I.points, f x w := by
    have hw := (maskWidth_le_maskMax T I.l I.n b w).trans
      (idealMax_bound I.l I.n (masked T b w))
    have hh := (maskMax_le_width_hits T I.l I.n b w).trans (Nat.mul_le_mul_right _ hw)
    simp only [f,Window.points,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hh
  refine (siteMean_mono hp (maskSites T I.l I.n) he).trans ?_
  rw [siteMean_const_mul,siteMean_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum (fun x hx => le_of_eq (masked_probability P T b hx))

def boundedCost (d₀ : ℕ) (u : ℝ) : ℝ := (2:ℝ)^(d₀^41) * u * (d₀:ℝ)^8

namespace Bounded
variable (h : CostInput A P Λ T a d u v)
include h

private theorem reduce (hd : 1 ≤ d) (hD : d ≤ d₀) :
    u * v^8 * (d:ℝ)^(8*A.ε) ≤ u * v * (d₀:ℝ)^8 := by
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hv : v^8 ≤ v := pow_le_of_le_one h.cost h.cost_le (by decide)
  have hε : 8*A.ε ≤ (8:ℕ) := by
    push_cast
    linarith only [A.ε_le]
  have hpow : (d:ℝ)^(8*A.ε) ≤ (d₀:ℝ)^8 := by
    refine (Real.rpow_le_rpow_of_exponent_le hp hε).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hD) 8
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv h.coeff) hpow (by positivity)
    (mul_nonneg h.coeff h.cost)

private theorem total (hp : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p) (hd : 1 ≤ d)
    (hD : d ≤ d₀) (hn : I.n ≤ d₀^41)
    (hg : ∀ x, 0 ≤ g x)
    (hx : ∀ x ∈ I.points, maskProduct P T A.b x ≤ u*v^8*(d:ℝ)^(8*A.ε)*g (x+a)) :
    I.mean P T A.b ≤ boundedCost d₀ u * v * (I.move a).weight g := by
  have hs : ∑ x ∈ I.points, g (x+a) = (I.move a).weight g := by
    unfold Window.weight
    refine sum_bij (fun x _ => x+a) ?_ (fun _ _ _ _ e => add_right_cancel e) ?_
      (fun _ _ => rfl)
    · intro x hx
      exact Window.mem_move.mpr (by simpa using hx)
    exact fun y hy => ⟨y-a,Window.mem_move.mp hy,sub_add_cancel _ _⟩
  have hb : ∑ x ∈ I.points, maskProduct P T A.b x ≤
      (u*v*(d₀:ℝ)^8) * ∑ x ∈ I.points, g (x+a) := by
    rw [mul_sum]
    exact sum_le_sum fun x h₁ => (hx x h₁).trans
      (mul_le_mul_of_nonneg_right (reduce h hd hD) (hg _))
  rw [hs] at hb
  have h₁ := h.coeff
  have h₂ := h.cost
  have h₃ : 0 ≤ (I.move a).weight g := sum_nonneg fun _ _ => hg _
  have hunit : ∀ z, 0 ≤ P z ∧ P z ≤ 1 := fun z =>
    ⟨A.θ.p_pos.le.trans (hp z).1, (hp z).2.trans (sub_le_self _ A.θ.p_pos.le)⟩
  exact (mean_le_product hunit I T A.b).trans
    ((mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show I.n-1 ≤ d₀^41 by omega)) hb (sum_nonneg fun _ _ =>
        maskProduct_nonneg hp _ _ _) (by positivity)).trans
      (le_of_eq (by unfold boundedCost; ring)))

theorem weighted (hp : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p) (hd : 1 ≤ d)
    (hD : d ≤ d₀) (hn : I.n ≤ d₀^41)
    (hg : ∀ z, A.weight Λ (PilotTransfer.translate z P) ≤ g z) :
    I.mean P T A.b ≤ boundedCost d₀ u * v * (I.move a).weight g := by
  apply total h hp hd hD hn
    (fun x => zero_le_one.trans ((A.one_le_weight _ _).trans (hg x)))
  intro x _
  apply (h.general x).trans
  have h₁ := h.coeff
  have h₂ := h.cost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (A.one_le_weight Λ _)
    (by norm_num : (0.1:ℝ) ≤ 1)).trans ((Real.rpow_one _).le.trans (hg _))

theorem clean (hp : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p) (hd : 1 ≤ d)
    (hD : d ≤ d₀) (hn : I.n ≤ d₀^41)
    (hc : A.CleanOn Λ d (I.l+a) I.n P) :
    I.mean P T A.b ≤ boundedCost d₀ u * v * I.n := by
  have h₁ : (I.move a).weight (fun _ => 1) = I.n := by
    rw [Window.weight,sum_const,nsmul_eq_mul,mul_one,Window.card_points]
    rfl
  rw [← h₁]
  apply total h hp hd hD hn (fun _ => zero_le_one)
  intro x hx
  rw [mul_one]
  exact h.clean x (hc _ (Window.mem_move.mpr (by simpa using hx) :
    x+a ∈ (I.move a).points))

end Bounded

#print axioms mean_le_product
#print axioms Bounded.weighted
#print axioms Bounded.clean
end MaskInduction
