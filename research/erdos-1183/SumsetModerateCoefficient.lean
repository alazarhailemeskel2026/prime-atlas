import SumsetModerateStability

/-!
# The exponent comparison on a clean interval

The inequalities here use the stability estimate and the indicated
finite growth inequalities only. There are three choices of test
length, namely k, l, or a length within 1+8M² of k+l from below.
The constant is uniform in the mask, the poset and the test length.
The last result includes the factor h for all persistent assignments.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {θ : Params} {M k l Z z m : ℕ} {C H : ℝ}

/-- Additive loss in the exponent beyond the stability constant C. -/
def loss (M : ℕ) (C : ℝ) : ℝ := C + 8*(M : ℝ)^2 + 4*M + 2

theorem loss_nonneg (M : ℕ) (hc : 0 ≤ C) : 0 ≤ loss M C := by
  unfold loss
  positivity

/-- The comparison required of the chosen test progression. -/
def Coefficient (θ : Params) (M : ℕ) (C H : ℝ) (k Z m : ℕ) : Prop :=
  (k : ℝ) + H - m ≤ xi θ / 16 * ((Z : ℝ) - m) + loss M C

private theorem length_bound (hM : 32 ≤ xi θ * M)
    {j N : ℕ} (hl : 0 < l) (hj : j ≤ Z) (hn : j ≤ N)
    (hg : l < 4*M ∨ N + M*(l-1) ≤ Z) :
    (l : ℝ) ≤ xi θ / 32 * ((Z : ℝ) - j) + 4*M + 1 := by
  have hx := xi_pos θ
  have hj' : (j : ℝ) ≤ Z := by exact_mod_cast hj
  have h := mul_nonneg hx.le (sub_nonneg.mpr hj')
  rcases hg with hs | hg
  · have hl' : (l : ℝ) ≤ 4*M := by exact_mod_cast hs.le
    linarith only [hl', h]
  · have hh : (j : ℝ) + (M : ℝ) * (l-1 : ℝ) ≤ Z := by
      have he := Nat.cast_le (α := ℝ) |>.mpr ((Nat.add_le_add_right hn _).trans hg)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hl, Nat.cast_one] at he
      exact he
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hm := mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hl')
    have h₁ := mul_le_mul_of_nonneg_left hh hx.le
    linarith only [h₁, hm, Nat.cast_nonneg (α := ℝ) M]

/-- Retain the original k terms when the support run is short
or the increase in cardinality pays for its length. -/
theorem coefficient_keep (hM : 32 ≤ xi θ * M) (hl : 0 < l)
    (hlz : l ≤ z) (hz : k + z ≤ Z + 1)
    (hst : H ≤ (l : ℝ) + rate θ * ((z : ℝ) - l) + C)
    (hg : l < 4*M ∨ k + M*(l-1) ≤ Z) :
    Coefficient θ M C H k Z k := by
  have hj := length_bound hM hl (show k ≤ Z by omega) le_rfl hg
  have hgap : (z : ℝ) - l ≤ (Z : ℝ) - k := by
    have hx : (z : ℝ) + k ≤ (Z : ℝ) + l := by exact_mod_cast (show z+k ≤ Z+l by omega)
    linarith only [hx]
  have hx := mul_le_mul (rate_bound θ) hgap
    (sub_nonneg.mpr (Nat.cast_le.mpr hlz)) (div_nonneg (xi_pos θ).le (by norm_num))
  unfold Coefficient loss
  linarith only [hj, hst, hx, sq_nonneg (M : ℝ)]

/-- Use the entire support run when k is small compared to Z-l. -/
theorem coefficient_other (hM : 32 ≤ xi θ * M) (hk : 0 < k)
    (hlz : l ≤ z) (hst : H ≤ (l : ℝ) + rate θ * ((z : ℝ) - l) + C)
    (hg : z + M*(k-1) ≤ Z) :
    Coefficient θ M C H k Z l := by
  have hj := length_bound hM hk (show l ≤ Z by omega) hlz (.inr hg)
  have hx := mul_le_mul (rate_bound θ) (show (z : ℝ) - l ≤ (Z : ℝ) - l by
      exact sub_le_sub (by exact_mod_cast (show z ≤ Z by omega)) le_rfl)
    (sub_nonneg.mpr (Nat.cast_le.mpr hlz)) (div_nonneg (xi_pos θ).le (by norm_num))
  unfold Coefficient loss
  linarith only [hj, hst, hx, sq_nonneg (M : ℝ)]

/-- A nearly additive test length can be used even when it exceeds k+l. -/
theorem coefficient_middle (hz : k + z ≤ Z + 1) (hm : m ≤ Z)
    (hst : H ≤ (l : ℝ) + rate θ * ((z : ℝ) - l) + C)
    (hg : k+l ≤ m + 1 + 8*M^2) :
    Coefficient θ M C H k Z m := by
  have h₁ : (k : ℝ) + z ≤ (Z : ℝ) + 1 := by exact_mod_cast hz
  have h₂ : (k : ℝ) + l ≤ (m : ℝ) + 1 + 8*(M : ℝ)^2 := by exact_mod_cast hg
  have h₃ := mul_le_mul_of_nonneg_left h₁ (rate_pos θ).le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (rate_one θ))
  have h₅ := mul_le_mul_of_nonneg_right (rate_bound θ)
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hm))
  have h₆ := mul_nonneg (rate_pos θ).le (sq_nonneg (M : ℝ))
  have h₇ := mul_nonneg (xi_pos θ).le (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hm))
  unfold Coefficient loss
  linarith only [hst, h₃, h₄, h₅, h₆, h₇, Nat.cast_nonneg (α := ℝ) M]

theorem exponent {A B L : ℝ} (ha : 0 ≤ A) (hL : 0 ≤ L)
    (h : B ≤ xi θ / 16 * A + L) :
    B - xi θ * A ≤ L - xi θ * (A-B) / 5 := by
  have hx := xi_pos θ
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - xi θ/5 by linarith [xi_le_one θ])
  have h₂ := mul_nonneg hx.le ha
  have h₃ := mul_nonneg hx.le h₂
  have h₄ := mul_nonneg hx.le hL
  linarith only [h₁, h₂, h₃, h₄]

/-- Exponent comparison with the factor h and the unused q-probabilities. -/
theorem Coefficient.price {T : Finset ℤ} {F : Candidate}
    (h : Coefficient θ M C (height F) k (maskSum T (supp F)).card m)
    (hc : 0 ≤ C) (hm : m ≤ (maskSum T (supp F)).card) :
    (F.size : ℝ) * ((2 : ℝ)^(-(m : ℝ)) * (1-θ.p)^((maskSum T (supp F)).card-m)) ≤
      (2 : ℝ)^(loss M C) * (2 : ℝ)^(-(k : ℝ) - xi θ * excess T F k/5) := by
  have h₁ := exponent (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hm)) (loss_nonneg M hc) h
  rw [← height_power, q_pow, decay, Nat.cast_sub hm]
  simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold excess
  linarith only [h₁]

#print axioms coefficient_keep
#print axioms coefficient_other
#print axioms coefficient_middle
#print axioms Coefficient.price
end SumsetModerate
