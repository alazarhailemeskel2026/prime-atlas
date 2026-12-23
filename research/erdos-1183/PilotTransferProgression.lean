import PilotTransferDefects

/-!
# The deterministic cost of a long progression failure

When an eligible progression fails the product test, look at the
dyadic index ceil(k/ε). Its scale is large enough for the step and
small enough for the second length cutoff. This gives the conditional
progression estimate with an explicit pilot weight. At a clean site
the weight may be omitted.

The available box need only fit the k terms being used. A finite band
of dyadic indices covers every k up to any prescribed upper length.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace PilotTransfer

theorem colorProb_bounds {θ : Params} {p : ℝ} (hp : θ.p ≤ p ∧ p ≤ 1 - θ.p) (b : Bool) :
    0 ≤ colorProb b p ∧ colorProb b p ≤ 1 - θ.p := by
  rcases hp with ⟨hl, hu⟩
  cases b
  · change 0 ≤ 1 - p ∧ 1 - p ≤ 1 - θ.p
    constructor <;> linarith [θ.p_pos]
  · exact ⟨θ.p_pos.le.trans hl, hu⟩

theorem ap_nonneg {θ : Params} {P : Profile} (hp : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (b : Bool) (d k : ℕ) (x : ℤ) : 0 ≤ ap b d k x P :=
  prod_nonneg fun _ _ => (colorProb_bounds (hp _) b).1

theorem ap_le_one {θ : Params} {P : Profile} (hp : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (b : Bool) (d k : ℕ) (x : ℤ) : ap b d k x P ≤ 1 := by
  apply prod_le_one
  · exact fun _ _ => (colorProb_bounds (hp _) b).1
  · exact fun _ _ => (colorProb_bounds (hp _) b).2.trans (sub_le_self _ θ.p_pos.le)

namespace DefectSystem

variable (S : DefectSystem)

/-- Absence of elementary defects at the specified site for every
tested scale at least d. Use the translated profile at that site. -/
def Clean (J : Finset ℕ) (d : ℕ) (P : Profile) : Prop :=
  ∀ j ∈ J, d ≤ 2 ^ j → ¬ S.elementary j P

def index (k : ℕ) : ℕ := ⌈(k : ℝ) / S.ε⌉₊

def band (j₀ K : ℕ) : Finset ℕ := Icc j₀ (S.index K)

/-- Cost coefficient before the step-dependent power of B. -/
def coefficient (j₀ : ℕ) : ℝ := (2 : ℝ) ^ (8 * (S.θ.c0 + j₀ + 1))

variable {S} {K k j₀ d : ℕ} {B Q : ℝ} {J : Finset ℕ} {x : ℤ} {P : Profile}

theorem band_large (h₀ : S.Large j₀) (K : ℕ) : ∀ j ∈ S.band j₀ K, S.Large j := by
  intro j hj
  exact h₀.trans (pow_le_pow_right₀ (by norm_num) (mem_Icc.mp hj).1)

theorem band_covers (hk : k ≤ K) (h₀ : j₀ ≤ S.index k) : S.index k ∈ S.band j₀ K :=
  mem_Icc.mpr ⟨h₀, Nat.ceil_mono (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hk) S.ε_pos.le)⟩

theorem index_lower (S : DefectSystem) (k : ℕ) : (k : ℝ) ≤ S.ε * S.index k := by
  rw [mul_comm]
  exact (div_le_iff₀ S.ε_pos).mp (Nat.le_ceil _)

theorem le_index (S : DefectSystem) (k : ℕ) : k ≤ S.index k := by
  exact_mod_cast (S.index_lower k).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) S.ε_le)

theorem index_upper (S : DefectSystem) (hk : 0 < k) : S.ε / 2 * S.index k ≤ k := by
  have hi : (S.index k : ℝ) < (k : ℝ) / S.ε + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) S.ε_pos.le)
  have h := mul_lt_mul_of_pos_left hi S.ε_pos
  rw [mul_add, mul_div_cancel₀ _ S.ε_pos.ne', mul_one] at h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [S.ε_le]

theorem index_step (h : Long S.ε S.θ d k) : d ≤ 2 ^ S.index k := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h.1
  have hlog : Real.logb 2 (2 * d) ≤ S.index k := by
    apply le_of_mul_le_mul_left _ S.ε_pos
    have hh := h.2.2
    unfold cutoff at hh
    linarith [S.index_lower k, S.θ.c0_min]
  have h₂ := (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 * d)).mp hlog
  rw [rpow_natCast] at h₂
  exact_mod_cast (show (d : ℝ) ≤ 2 ^ S.index k by linarith)

/-- The chosen dyadic scale detects an actual failed long product. -/
theorem index_defect (h : Long S.ε S.θ d k) (hsp : apSpan d k ≤ 2 * S.R + 1)
    (hf : longFailure S.A S.b d k x P) : S.elementary (S.index k) (translate x P) := by
  have hz : (0 : ℤ) ∈ origins 1 (S.index k) :=
    mem_offsets.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩
  have hd : d ∈ steps (S.index k) :=
    mem_steps.mpr ((index_step h).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hk : k ∈ S.longSet (S.index k) d :=
    mem_longSet.mpr ⟨h, S.index_upper h.2.1, hsp⟩
  apply long_defect hz hd hk
  exact (long_local S.A S.b d k x 0 P (translate x P) (fun i _ => by simp [translate])).mp hf

theorem coefficient_ge_one (S : DefectSystem) (j₀ : ℕ) : 1 ≤ S.coefficient j₀ := by
  apply one_le_rpow (by norm_num)
  have hh : 0 ≤ S.θ.c0 := zero_le_one.trans S.θ.c0_min
  positivity

private theorem coefficient_power (S : DefectSystem) (j₀ : ℕ) (hb : 1 ≤ B) :
    S.coefficient j₀ * B ^ (8 * S.ε) =
      (2 : ℝ) ^ (8 * (S.θ.c0 + j₀ + 1 + S.ε * logb 2 B)) := by
  have he : B ^ (8 * S.ε) = (2 : ℝ) ^ (logb 2 B * (8 * S.ε)) := by
    rw [rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hb)]
  rw [coefficient, he, ← rpow_add (by norm_num)]
  congr 1
  ring

private theorem size_of_charge {i : ℕ} (hi : k ≤ i) (h : (2 : ℝ) ^ (1000 * i) ≤ Q) :
    (2 : ℝ) ^ (8 * (k : ℝ)) ≤ Q ^ (0.1 : ℝ) := by
  apply le_trans _ (rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 0.1))
  rw [← rpow_natCast_mul (by norm_num)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [show (k : ℝ) ≤ i by exact_mod_cast hi]

/-- General pointwise estimate. Q can be the translated weight or
one if no such failure is possible. -/
theorem progression_bound (hA : 8 ≤ S.A) (hd : 0 < d) (hk : 0 < k)
    (hb : (d : ℝ) ≤ B) (hsp : apSpan d k ≤ 2 * S.R + 1)
    (hJ : j₀ ≤ S.index k → S.index k ∈ J)
    (hp : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1 - S.θ.p)
    (hq : 1 ≤ Q) (hcharge : ∀ i ∈ J, d ≤ 2 ^ i →
      S.elementary i (translate x P) → (2 : ℝ) ^ (1000 * i) ≤ Q) :
    ap S.b d k x P ≤
      S.coefficient j₀ * B ^ (8 * S.ε) * Q ^ (0.1 : ℝ) * (2 : ℝ) ^ (-(8 * k : ℝ)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb' := hd'.trans hb
  have hM : 1 ≤ S.coefficient j₀ * B ^ (8 * S.ε) :=
    one_le_mul_of_one_le_of_one_le (S.coefficient_ge_one j₀)
      (one_le_rpow hb' (mul_nonneg (by norm_num) S.ε_pos.le))
  have hQ : 1 ≤ Q ^ (0.1 : ℝ) := one_le_rpow hq (by norm_num)
  have hlog := logb_nonneg (by norm_num : (1 : ℝ) < 2) hb'
  have he := mul_nonneg S.ε_pos.le hlog
  rw [rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  have htriv := mul_le_of_le_one_right
    (show 0 ≤ (2 : ℝ) ^ (8 * (k : ℝ)) by positivity) (ap_le_one hp S.b d k x)
  by_cases hsmall : (k : ℝ) ≤ S.θ.c0 + j₀ + 1 + S.ε * logb 2 B
  · apply htriv.trans
    apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans hM) hQ)
    rw [coefficient_power S j₀ hb']
    exact rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hsmall (by norm_num))
  have hj : j₀ ≤ S.index k := by
    have hh : (j₀ : ℝ) ≤ k := by linarith [S.θ.c0_min]
    exact (Nat.cast_le.mp hh).trans (S.le_index k)
  have hlong : Long S.ε S.θ d k := by
    refine ⟨hd, hk, ?_⟩
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (zero_lt_one.trans_le hd') hb
    have hl' := mul_le_mul_of_nonneg_left hl S.ε_pos.le
    unfold cutoff
    rw [logb_mul (by norm_num) (zero_lt_one.trans_le hd').ne',
      logb_self_eq_one (by norm_num)]
    linarith [S.ε_le, Nat.cast_nonneg (α := ℝ) j₀]
  by_cases hf : longFailure S.A S.b d k x P
  · have hfail := hcharge _ (hJ hj) (index_step hlong) (index_defect hlong hsp hf)
    exact htriv.trans ((size_of_charge (S.le_index k) hfail).trans
      (le_mul_of_one_le_left (zero_le_one.trans hQ) hM))
  · have hgood : ap S.b d k x P ≤ (2 : ℝ) ^ (-(S.A * k)) := le_of_not_gt hf
    apply le_trans _ (one_le_mul_of_one_le_of_one_le hM hQ)
    apply le_trans (mul_le_mul_of_nonneg_left hgood (by positivity))
    rw [← rpow_add (by norm_num)]
    apply rpow_le_one_of_one_le_of_nonpos (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg k)]

end DefectSystem
#print axioms DefectSystem.band_covers
#print axioms DefectSystem.index_defect
#print axioms DefectSystem.progression_bound

end PilotTransfer
