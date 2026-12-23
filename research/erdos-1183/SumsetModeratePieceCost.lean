import SumsetModerateStability

/-!
# Exponential savings for a moderate piece

Here h is the total number of assignments and h₀ counts the
assignments used. The padding loss is bounded by a constant times
(1+Z)^6 2^(8κZ), and separation costs 2^(ωZ). Under either the
excess bound or the exceptional assignment bound, three of the
four decay factors absorb the polynomial, leaving a uniform
exponential saving. The variables h, h₀ and E may be real.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {θ : Params} {k s Z : ℕ} {κ E h h₀ B R : ℝ}

def pieceRate (θ : Params) := xi θ / 10^10

theorem pieceRate_pos (θ : Params) : 0 < pieceRate θ :=
  div_pos (xi_pos θ) (by norm_num)

theorem polynomial_cost (θ : Params) (Z : ℕ) :
    (1+(Z : ℝ))^6 * decay (pieceRate θ) Z ^ 4 ≤
      series (pieceRate θ) ^ 3 * decay (pieceRate θ) Z := by
  have hh := envelope_sum (pieceRate_pos θ) {Z}
  rw [sum_singleton] at hh
  have hs := pow_le_pow_left₀ (envelope_nonneg _ _) hh 3
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (decay_pos _ Z).le)
  unfold envelope
  exact le_of_eq (by ring)

/-- Either source of saving suffices. The powers on the left
are the exposure loss, the padding loss and the clean mean cost. -/
theorem piece_saving (hκ : κ ≤ xi θ / 10^14) (hk : k ≤ s)
    (hb : (s : ℝ)-k ≤ E) (hh : 0 ≤ h) (h₀' : h₀ ≤ h)
    (hcase : (Z : ℝ) ≤ 100000000*E ∨ h₀ ≤ h*(2 : ℝ)^(-(8/1000 : ℝ)*Z)) :
    h₀ * ((2 : ℝ)^(omegaRate θ*Z) * (2 : ℝ)^(8*κ*Z) *
      (2 : ℝ)^(-(k : ℝ)-xi θ*E/5)) ≤ h * (progCost θ k s * decay (pieceRate θ) Z ^ 4) := by
  have hx := (xi_pos θ).le
  have hb' := mul_le_mul_of_nonneg_left hb hx
  have hE := mul_nonneg hx ((sub_nonneg.mpr (Nat.cast_le.mpr hk)).trans hb)
  have hκ' := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg Z)
  have hZ := mul_nonneg hx (Nat.cast_nonneg (α := ℝ) Z)
  have hZ' := mul_le_mul_of_nonneg_right (xi_le_one θ) (Nat.cast_nonneg Z)
  suffices ∃ e : ℝ, h₀ ≤ h * (2 : ℝ)^e ∧
      e + omegaRate θ*Z + 8*κ*Z - xi θ*E/5 + rho θ*((s : ℝ)-k) ≤
        -4*pieceRate θ*Z by
    obtain ⟨e, he, hb''⟩ := this
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2 : ℝ)^(omegaRate θ*Z) *
      (2 : ℝ)^(8*κ*Z) * (2 : ℝ)^(-(k : ℝ)-xi θ*E/5))).trans
    rw [mul_assoc h]
    apply mul_le_mul_of_nonneg_left _ hh
    unfold progCost decay
    rw [← Real.rpow_mul_natCast (by norm_num)]
    repeat rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hb'']
  rcases hcase with hlarge | hsmall
  · refine ⟨0, by simpa using h₀', ?_⟩
    have hl := mul_le_mul_of_nonneg_left hlarge hx
    unfold omegaRate rho pieceRate
    linarith only [hb', hκ', hZ, hl]
  · refine ⟨-(8/1000 : ℝ)*Z, hsmall, ?_⟩
    unfold omegaRate rho pieceRate
    linarith only [hb', hκ', hZ, hZ', hE]

theorem piece_price (hκ : κ ≤ xi θ / 10^14) (hk : k ≤ s)
    (hb : (s : ℝ)-k ≤ E) (hh : 0 ≤ h) (h₀' : h₀ ≤ h) (hp : 0 ≤ h₀)
    (hcase : (Z : ℝ) ≤ 100000000*E ∨ h₀ ≤ h*(2 : ℝ)^(-(8/1000 : ℝ)*Z))
    (hB : 0 ≤ B) (hr : R ≤ B*(1+(Z : ℝ))^6*(2 : ℝ)^(8*κ*Z)) :
    h₀ * (2 : ℝ)^(omegaRate θ*Z) * R * (2 : ℝ)^(-(k : ℝ)-xi θ*E/5) ≤
      h * B * series (pieceRate θ)^3 * progCost θ k s * decay (pieceRate θ) Z := by
  have he := piece_saving hκ hk hb hh h₀' hcase
  have hj := polynomial_cost θ Z
  have hw : 0 ≤ progCost θ k s := by unfold progCost; positivity
  calc
    _ ≤ h₀ * (2 : ℝ)^(omegaRate θ*Z) * (B*(1+(Z : ℝ))^6*(2 : ℝ)^(8*κ*Z)) *
        (2 : ℝ)^(-(k : ℝ)-xi θ*E/5) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
    _ = B*(1+(Z : ℝ))^6 * (h₀ * ((2 : ℝ)^(omegaRate θ*Z) * (2 : ℝ)^(8*κ*Z) *
        (2 : ℝ)^(-(k : ℝ)-xi θ*E/5))) := by ring
    _ ≤ B*(1+(Z : ℝ))^6 * (h * (progCost θ k s * decay (pieceRate θ) Z ^ 4)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = h*B*progCost θ k s*((1+(Z : ℝ))^6 * decay (pieceRate θ) Z ^ 4) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hj
      (by positivity : 0 ≤ h*B*progCost θ k s)).trans_eq (by ring)

#print axioms polynomial_cost
#print axioms piece_saving
#print axioms piece_price
end SumsetModerate
