import SparsePenaltyEstimate
import SparsePenaltyBudget
import SparsePenaltyRates

/-!
# Closing the deterministic comparison at the sparse exponents

With X = n^(1/1000), the leading coefficient is C(1−1/(2X)).
The smaller-scale coefficient below is C(1−3/(4X)). At shift weight
at least 1/X the difference pays for all four losses. A model of
penalty at least X^800 has nonpositive score on the good event.
For the other models the bound X^850 suffices. The good event is
specified explicitly and no assertion is made here about its probability.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical


variable {X C q : ℝ}

theorem smaller_bounds (hx : 16 ≤ X) (hc : 1 ≤ C) :
    0 ≤ smallerCoeff C X ∧ smallerCoeff C X ≤ C := by
  have hx' : 0 < X := by linarith
  have hc' := zero_lt_one.trans_le hc
  have ht : 3 / (4 * X) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨mul_nonneg hc'.le (sub_nonneg.mpr ht),
    mul_le_of_le_one_right hc'.le (sub_le_self _ (by positivity))⟩

theorem gain (hx : 0 < X) (hc : 0 ≤ C) (hq : 1/X ≤ q) :
    smallerCoeff C X * q + C / (4 * X^2) ≤ leading C X * q := by
  have ht : C / (4 * X^2) ≤ C / (4 * X) * q := by
    calc
      _ = C / (4 * X) * (1/X) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  refine (add_le_add le_rfl ht).trans ?_
  unfold leading smallerCoeff
  exact le_of_eq (by ring)

variable {P : Type} [PartialOrder P] [Fintype P]
variable {A S : Finset ℤ} {s : ℤ} {a : P → ℕ} {k : ℕ}
variable {ρ : ℝ} {Y : Set ℤ} {fee cap : ℕ → ℝ}

/-- Large penalty case of the deterministic induction. -/
theorem large_case (ha : ∀ x, 0 < a x) (hf : Fits A s a)
    (hs : Scale X (D P) (penalty A s a (X^200)) k)
    (hc : 1 ≤ C) (hz : (0 : ℤ) ∈ S)
    (htest : ∀ I ∈ ideals P, ∀ t ∈ S, rank s a I + t ∈ Y)
    (hρ : 0 ≤ ρ) (h₂ : 2 * ρ ≤ 1) (hq : 1/X ≤ ρ ^ (S.card - 1))
    (hfee : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X^400 → 0 ≤ fee n ∧ fee n ≤ X^80)
    (hcap : ∀ n : ℕ, X^60 ≤ (n : ℝ) → (n : ℝ) ≤ X^400 → (D P : ℝ) ≤ cap n)
    (hsmall : Smaller A S Y (X^60) (X^400) (smallerCoeff C X) (2 * C / X^6) ρ fee cap) :
    ((ideals P).card : ℝ) ≤
      leading C X * ρ ^ (S.card - 1) * penalty A s a (X^200) := by
  have hx := hs.pos
  have hc' := zero_lt_one.trans_le hc
  have hk := Nat.cast_pos (α := ℝ) |>.mp hs.kpos
  obtain ⟨p⟩ := plan_exists ha hf (pow_pos hx 200) (pow_pos hx 250) hk
  obtain ⟨hm, hm'⟩ := smaller_bounds hs.large hc
  have h : p.Step S Y (X^60) (X^400) (smallerCoeff C X) (2*C/X^6) ρ (X^80) fee cap :=
    ⟨hz, htest, hm, by positivity, hρ, h₂, by positivity,
      by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hs.ceiling, hfee, hcap, hsmall⟩
  have he := h.estimate
  have hw := p.waste_real
  simp only [Nat.cast_mul, Nat.cast_ofNat] at he hw
  have hn := (p.run_count_real (one_le_pow₀ hs.one)).trans hs.count
  have hr : ρ ≤ 1 := (show ρ ≤ 2 * ρ by rw [two_mul]; exact le_add_of_nonneg_right hρ).trans h₂
  have hm'' : smallerCoeff C X * ρ ^ (S.card - 1) ≤ C :=
    (mul_le_of_le_one_right hm (pow_le_one₀ hρ hr)).trans hm'
  have hb := hs.absorb hn p.span_le hc (mul_nonneg hm (pow_nonneg hρ _)) hm''
  exact he.trans ((add_le_add (hw.trans hs.loss) le_rfl).trans
    (hb.trans (mul_le_mul_of_nonneg_right (gain hx hc'.le hq) hs.gpos.le)))

/-- The direct count on ordinary levels when G is small. -/
theorem small_case (ha : ∀ x, 0 < a x) (hf : Fits A s a) (hx : 16 ≤ X)
    (hd : (D P : ℝ)^4 ≤ X) (hg : penalty A s a (X^200) ≤ X^800) :
    ((ideals P).card : ℝ) ≤ X^850 := by
  have hx' := le_trans (by norm_num : (1 : ℝ) ≤ 16) hx
  have hd' : (1 : ℝ) ≤ D P := by exact_mod_cast Nat.succ_le_of_lt (D_pos P)
  have hd'' := (le_self_pow₀ hd' (by decide : (4 : ℕ) ≠ 0)).trans hd
  have h₁ : 1 ≤ X^800 := one_le_pow₀ hx'
  have hp := zero_lt_one.trans_le hx'
  calc
    _ ≤ (penalty A s a (X^200) + 1) * D P := by_levels ha hf (one_le_pow₀ hx')
    _ ≤ (X^800 + X^800) * X :=
      mul_le_mul (add_le_add hg h₁) hd'' (Nat.cast_nonneg _) (by positivity)
    _ = 2 * X^801 := by ring
    _ ≤ X * X^801 := mul_le_mul_of_nonneg_right
      ((show (2 : ℝ) ≤ 16 by norm_num).trans hx) (pow_nonneg hp.le _)
    _ = X^802 := by ring
    _ ≤ X^850 := pow_le_pow_right₀ hx' (by decide)

/-- Active-set bound for every model attaining the carrier tests. -/
def WidthEvent (G : Test) (X : ℝ) (Y : Set ℤ) : Prop :=
  ∀ (Q : Type) [PartialOrder Q] [Fintype Q] (b : Q → ℕ) (v : ℤ),
    G.Valid Y b v → (D Q : ℝ)^20 ≤ X

theorem good_bound (G : Test) (hx : 16 ≤ X) (hc : 1 ≤ C)
    (hk : X^120 ≤ (k : ℝ)) (hk' : (k : ℝ) ≤ 2 * X^120)
    (hz : (0 : ℤ) ∈ G.mask) (hρ : 0 ≤ ρ) (h₂ : 2 * ρ ≤ 1)
    (hq : 1/X ≤ ρ ^ (G.mask.card - 1))
    (hp : G.price = X^200)
    (hm : G.multiplier = leading C X * ρ ^ (G.mask.card - 1))
    (hwidth : WidthEvent G X Y)
    (hfee : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X^400 → 0 ≤ fee n ∧ fee n ≤ X^80)
    (hcap : ∀ n : ℕ, X^60 ≤ (n : ℝ) → (n : ℝ) ≤ X^400 →
      ∀ d : ℕ, (d : ℝ)^20 ≤ X → (d : ℝ) ≤ cap n)
    (hsmall : Smaller G.sites G.mask Y (X^60) (X^400) (smallerCoeff C X) (2*C/X^6) ρ fee cap) :
    G.optimum Y ≤ X^850 := by
  have h := G.attained Y
  have hx' : 0 < X := by linarith
  generalize G.optimum Y = v at h ⊢
  cases h with
  | empty => exact pow_nonneg hx'.le _
  | @model Q ord fin b u hv =>
    have hd₀ := hwidth Q b u hv
    have hd₁ : (1 : ℝ) ≤ D Q := by exact_mod_cast Nat.succ_le_of_lt (D_pos Q)
    have hd := (pow_le_pow_right₀ hd₁ (by decide : (4:ℕ) ≤ 20)).trans hd₀
    by_cases hg : penalty G.sites u b (X^200) ≤ X^800
    · exact (G.score_le b u).trans (small_case hv.positive hv.allowed hx hd hg)
    have hs : Scale X (D Q) (penalty G.sites u b (X^200)) k :=
      ⟨hx, hd₁, hd, (not_le.mp hg).le, hk, hk'⟩
    have hb := large_case hv.positive hv.allowed hs hc hz hv.tests hρ h₂ hq hfee
      (fun n h₁ h₂ => hcap n h₁ h₂ _ hd₀) hsmall
    rw [Test.score, hp, hm]
    exact (sub_nonpos.mpr hb).trans (pow_nonneg hx'.le _)

#print axioms gain
#print axioms large_case
#print axioms small_case
#print axioms good_bound
end SparsePenalty
