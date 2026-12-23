import ShortFactorFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A progression from short factors

This proves the short-factor lemma of the local width argument.
If the factors contain zero, have at most X^(1/50) elements and
give at most X^(26/25) distinct sums, then the sumset contains
a positive-step progression of length at least

    1 + ∑ (|Eᵢ| − 1) − 16 X^(4/5).

In particular, X ≥ (32/η)⁵ suffices for the lower bound ηX/2 if
the sum of the excess sizes is at least ηX. Neither a bound on the
number of factors nor a lower bound greater than one on their sizes
is required. Both integer translates and unshifted sums are allowed.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset Filter
open scoped Pointwise
universe u
variable {ι : Type u} {I : Finset ι} {E : ι → Finset ℕ}

/-- The quantitative error for the exponents in the local lemma. -/
theorem loss_bound {h t : ℕ} {X : ℝ} (hx : 0 ≤ X)
    (hh : (h : ℝ) ≤ X ^ (1/50 : ℝ))
    (ht : (t : ℝ)^4 ≤ 16 * X ^ (26/25 : ℝ)) :
    2 * (h : ℝ) * (t : ℝ)^3 ≤ 16 * X ^ (4/5 : ℝ) := by
  have ht' : (t : ℝ) ≤ 2 * X ^ (13/50 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast hx,
      show (13/50 : ℝ) * ((4 : ℕ) : ℝ) = 26/25 by norm_num,
      show (2 : ℝ)^4 = 16 by norm_num]
    exact ht
  calc
    _ ≤ 2 * X ^ (1/50 : ℝ) * (2 * X ^ (13/50 : ℝ))^3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num))
        (pow_le_pow_left₀ (by positivity) ht' _) (by positivity) (by positivity)
    _ = 16 * (X ^ (1/50 : ℝ) * (X ^ (13/50 : ℝ))^3) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx, ← Real.rpow_add_of_nonneg hx
        (by norm_num : (0 : ℝ) ≤ 1/50) (by norm_num),
        show (1/50 : ℝ) + 13/50 * ((3 : ℕ) : ℝ) = 4/5 by norm_num]

/-- The error bound holds uniformly for every nonnegative real scale. -/
theorem progression_rate {X : ℝ} (hx : 0 ≤ X) (hz : ∀ i ∈ I, 0 ∈ E i)
    (hh : ∀ i ∈ I, ((E i).card : ℝ) ≤ X ^ (1/50 : ℝ))
    (hm : ((∑ i ∈ I, E i).card : ℝ) ≤ X ^ (26/25 : ℝ)) :
    ∃ a d L : ℕ, 0 < d ∧ (∀ j < L, a + j*d ∈ ∑ i ∈ I, E i) ∧
      (excess I E : ℝ) + 1 ≤ L + 16 * X ^ (4/5 : ℝ) := by
  obtain ⟨h, hb, hh'⟩ : ∃ h : ℕ, (∀ i ∈ I, (E i).card - 1 ≤ h) ∧
      (h : ℝ) ≤ X ^ (1/50 : ℝ) := by
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp, by rw [Nat.cast_zero]; exact Real.rpow_nonneg hx _⟩
    obtain ⟨j,hj,hmax⟩ := I.exists_max_image (fun i => (E i).card) hne
    exact ⟨(E j).card, fun i hi => (Nat.sub_le _ _).trans (hmax i hi), hh j hj⟩
  obtain ⟨a,d,L,t,hd,ha,_,_,ht,hL⟩ := finite_progression hz hb
  have ht' : (t : ℝ)^4 ≤ 16 * ((∑ i ∈ I, E i).card : ℝ) := by exact_mod_cast ht
  have hL' : (excess I E : ℝ) + 1 ≤ (L : ℝ) + 2 * (h : ℝ) * (t : ℝ)^3 := by
    exact_mod_cast hL
  have he := loss_bound hx hh' (ht'.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
  exact ⟨a,d,L,hd,ha,hL'.trans (add_le_add le_rfl he)⟩

/-- A sufficient threshold depending only on η. -/
theorem small_loss {X η : ℝ} (hx : 0 ≤ X) (hη : 0 < η) (ht : (32/η)^5 ≤ X) :
    16 * X ^ (4/5 : ℝ) ≤ η * X / 2 := by
  have h1 : 32 / η ≤ X ^ (1/5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hx,
      show (1/5 : ℝ) * ((5 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact ht
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp h1)
    (Real.rpow_nonneg hx (4/5 : ℝ))
  rw [mul_right_comm _ η, ← Real.rpow_add_of_nonneg hx
    (by norm_num : (0 : ℝ) ≤ 1/5) (by norm_num),
    show (1/5 : ℝ) + 4/5 = 1 by norm_num, Real.rpow_one] at h2
  linarith only [h2]

/-- The progression conclusion at an explicit threshold. -/
theorem progression_at {X η : ℝ} (hx : 0 ≤ X) (hη : 0 < η) (ht : (32/η)^5 ≤ X)
    (hz : ∀ i ∈ I, 0 ∈ E i)
    (hh : ∀ i ∈ I, ((E i).card : ℝ) ≤ X ^ (1/50 : ℝ))
    (hm : ((∑ i ∈ I, E i).card : ℝ) ≤ X ^ (26/25 : ℝ))
    (he : η * X ≤ (excess I E : ℝ)) :
    ∃ a d L : ℕ, 0 < d ∧ η * X / 2 ≤ L ∧ ∀ j < L, a + j*d ∈ ∑ i ∈ I, E i := by
  obtain ⟨a,d,L,hd,ha,hL⟩ := progression_rate hx hz hh hm
  exact ⟨a,d,L,hd,by linarith only [hL, he, small_loss hx hη ht],ha⟩

/-- For every positive η, one lower bound on X works uniformly for
all finite collections of short factors. -/
theorem progression (η : ℝ) (hη : 0 < η) :
    ∀ᶠ (X : ℕ) in atTop, ∀ {ι : Type u} (I : Finset ι) (E : ι → Finset ℕ),
      (∀ i ∈ I, 0 ∈ E i) →
      (∀ i ∈ I, ((E i).card : ℝ) ≤ (X : ℝ) ^ (1/50 : ℝ)) →
      ((∑ i ∈ I, E i).card : ℝ) ≤ (X : ℝ) ^ (26/25 : ℝ) →
      η * X ≤ (excess I E : ℝ) →
      ∃ a d L : ℕ, 0 < d ∧ η * X / 2 ≤ L ∧ ∀ j < L, a + j*d ∈ ∑ i ∈ I, E i := by
  apply (eventually_ge_atTop ((32/η)^5)).natCast_atTop.mono
  intro X ht ι I E hz hh hm he
  exact progression_at (Nat.cast_nonneg X) hη ht hz hh hm he

/-- A translate inside an arbitrary integer carrier also supplies
a progression. The carrier need not be an interval. -/
theorem translated {X η : ℝ} (hx : 0 ≤ X) (hη : 0 < η) (ht : (32/η)^5 ≤ X)
    (hz : ∀ i ∈ I, 0 ∈ E i)
    (hh : ∀ i ∈ I, ((E i).card : ℝ) ≤ X ^ (1/50 : ℝ))
    (hm : ((∑ i ∈ I, E i).card : ℝ) ≤ X ^ (26/25 : ℝ))
    (he : η * X ≤ (excess I E : ℝ))
    {u : ℤ} {Y : Finset ℤ} (hy : ∀ x ∈ ∑ i ∈ I, E i, u + (x : ℤ) ∈ Y) :
    ∃ (b : ℤ) (d L : ℕ), 0 < d ∧ η * X / 2 ≤ L ∧
      ∀ j < L, b + ((j*d : ℕ) : ℤ) ∈ Y := by
  obtain ⟨a,d,L,hd,hL,ha⟩ := progression_at hx hη ht hz hh hm he
  refine ⟨u + a,d,L,hd,hL,?_⟩
  intro j hj
  simpa only [Nat.cast_add, add_assoc] using hy _ (ha j hj)

#print axioms progression_rate
#print axioms progression_at
#print axioms progression
#print axioms translated
end ShortFactor
