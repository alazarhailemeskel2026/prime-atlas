import CarrierCountCost
import MaskInductionExceptions
import MaskInductionCharges
import MaskBandRows
import PilotTransferDifferences

/-!
# Uniform cutoffs and summable charges for discarded levels

The cutoffs precede the ambient length and the finite pilot law. The
mask cardinality estimate is conditional on eligibility at the given
scale. The last estimate adds one bounded-scale term and a finite
family of larger-scale terms with an absolute summable exponent.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open CarrierCount (dyadic dyadic_one dyadic_pos)
open scoped Classical
noncomputable section

namespace TransferConnect

def widthExponent : ℝ := 1 / 10^10
def localConstant : ℝ := widthExponent / 20000
def epsilonCut : ℝ := localConstant / 8
def exponentCut : ℝ := 40 / localConstant

theorem epsilonCut_pos : 0 < epsilonCut := by
  norm_num [epsilonCut, localConstant, widthExponent]

theorem epsilonCut_le : epsilonCut ≤ 1 := by
  norm_num [epsilonCut, localConstant, widthExponent]

theorem params (S : DefectSystem) (he : S.ε < epsilonCut) (ha : exponentCut < S.A) :
    CarrierCount.MaskParameters S localConstant widthExponent := by
  have hc : 0 < localConstant := by norm_num [localConstant, widthExponent]
  have ht := (div_lt_iff₀ hc).mp ha
  exact ⟨hc, by norm_num [localConstant, widthExponent],
    by norm_num [localConstant, widthExponent], by norm_num [widthExponent],
    he.le.trans (by unfold epsilonCut; linarith),
    (div_pos (by norm_num : (0:ℝ) < 40) hc).trans ha, by linarith⟩

variable {θ : Params} {m M k d s : ℕ} {β w F G : ℝ}
    {P : Profile} {D : Finset ℤ} {H : Candidate} {I : Window}

theorem dyadic_power (k : ℕ) (v : ℝ) :
    dyadic k ^ v = (2 : ℝ) ^ (v * (k:ℝ)) := by
  rw [dyadic, ← Real.rpow_natCast_mul (by norm_num), mul_comm v]

theorem fit_of_large (hk : 2*d ≤ k) : (d:ℝ) ≤ dyadic k ^ (0.9:ℝ) := by
  have he : 2*(d:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (2:ℝ)^d := by exact_mod_cast (show d ≤ 2^d from Nat.lt_two_pow_self.le)
    _ ≤ _ := by
      rw [dyadic_power, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The admissible mask cost bounds the number of shifts at any
prescribed positive power of the scale, once the index is large. -/
theorem eligible_size (hβ : 0 < β) (hθ : series β ≤ sigma θ * k)
    (hw : dyadic k ^ (-0.001:ℝ) ≤ decay (sigma θ) s) :
    (s:ℝ) ≤ dyadic k ^ β := by
  have hs := sigma_pos θ
  rw [dyadic_power, decay, Real.rpow_le_rpow_left_iff (by norm_num)] at hw
  have h₁ : sigma θ * (s:ℝ) ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₂ : envelope β k ≤ sigma θ * k := by
    have := envelope_sum hβ {k}
    rw [sum_singleton] at this
    exact this.trans hθ
  have h₃ : (k:ℝ) * decay β k ≤ sigma θ := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k + 1 by positivity)
    calc
      _ = ((k:ℝ) + 1) * k * decay β k := by ring
      _ ≤ envelope β k := by
        exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
          (decay_pos _ _).le
      _ ≤ _ := h₂.trans (by nlinarith)
  have h₄ : decay β k * dyadic k ^ β = 1 := by
    rw [decay, dyadic_power, ← Real.rpow_add (by norm_num)]
    ring_nf
    exact Real.rpow_zero _
  apply le_of_mul_le_mul_left _ hs
  calc
    _ ≤ (k:ℝ) := h₁
    _ = ((k:ℝ) * decay β k) * dyadic k ^ β := by rw [mul_assoc, h₄, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg (dyadic_pos _).le _)

theorem eligible_threshold (θ : Params) (β : ℝ) (hβ : 0 < β) :
    ∃ m : ℕ, ∀ k ≥ m, ∀ s : ℕ,
      dyadic k ^ (-0.001:ℝ) ≤ decay (sigma θ) s → (s:ℝ) ≤ dyadic k ^ β := by
  obtain ⟨m,hm⟩ := exists_nat_gt (series β / sigma θ)
  refine ⟨m,fun k hk s hw => eligible_size hβ ?_ hw⟩
  rw [mul_comm]
  exact (div_le_iff₀ (sigma_pos θ)).mp (hm.le.trans (Nat.cast_le.mpr hk))

theorem largest_lt {f : ℤ → Prop} (ha : H.Admissible I.l I.n f)
    (J : Finset H.carrier) : largest H J < I.n := by
  refine lt_of_le_of_lt (Finset.sup_le ?_) (mass_lt_length ha)
  intro x _
  exact single_le_sum (f := H.weight) (fun _ _ => Nat.zero_le _) (mem_univ x)

theorem large_index {f : ℤ → Prop} (ha : H.Admissible I.l I.n f)
    {J : Finset H.carrier} (hi : I.n ≤ M) (hl : 2^m ≤ largest H J) :
    Nat.log 2 (largest H J) ∈ Ico m M := by
  refine mem_Ico.mpr ⟨?_,?_⟩
  · exact Nat.le_log_of_pow_le (by decide) hl
  · exact lt_of_le_of_lt (Nat.log_le_self _ _) ((largest_lt ha J).trans_le hi)

def allowance (m : ℕ) : ℝ := 10000 * (dyadic m + series 0.002)

theorem finite_sum (B : Finset ℕ) :
    ∑ k ∈ B, dyadic k ^ (-0.002:ℝ) ≤ series 0.002 := by
  refine le_trans (sum_le_sum ?_) (envelope_sum (by norm_num : (0:ℝ) < 0.002) B)
  intro k _
  rw [dyadic_power]
  change decay 0.002 k ≤ _
  exact le_mul_of_one_le_left (decay_pos _ _).le
    (one_le_pow₀ (by simp))

theorem charge_mean {R₀ : Signs → ℝ} {R : ℕ → Signs → ℝ} (B : Finset ℕ)
    (hw : 0 ≤ w) (hf : 0 ≤ F) (hg : F ≤ G)
    (h₀ : siteMean P D R₀ ≤ 10000 * w * dyadic m * F)
    (h : ∀ k ∈ B, siteMean P D (R k) ≤ 10000 * w * (dyadic k)^(-0.002:ℝ) * F) :
    siteMean P D (fun v => R₀ v + ∑ k ∈ B, R k v) ≤ allowance m * w * G := by
  rw [siteMean_add, siteMean_sum]
  calc
    _ ≤ 10000 * w * dyadic m * F +
        ∑ k ∈ B, 10000 * w * (dyadic k)^(-0.002:ℝ) * F :=
      add_le_add h₀ (sum_le_sum h)
    _ = 10000 * (dyadic m + ∑ k ∈ B, dyadic k ^ (-0.002:ℝ)) * w * F := by
      rw [← sum_mul, ← mul_sum]
      ring
    _ ≤ allowance m * w * F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (finite_sum B)) (by norm_num)) hw) hf
    _ ≤ allowance m * w * G :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg
        (mul_nonneg (by norm_num) (add_nonneg (dyadic_pos _).le (series_nonneg _))) hw)

#print axioms params
#print axioms eligible_threshold
#print axioms charge_mean

end TransferConnect
