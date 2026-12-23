import CarrierCountRates
import PilotTransferDefs

/-!
# Parameters for conditional sampling on an interval

Here B is a real scale and X is the integer budget for a carrier of at
most B^50 sites. We give the cutoff comparison for all possible steps
and all neighboring dyadic scales. The constants are independent of
the carrier position, its shift and the color.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter PilotTransfer
noncomputable section

def localX (B : ℝ) : ℕ := ⌈50 * logb 2 B⌉₊ + 1
def localLength (B c : ℝ) : ℕ := ⌈c * localX B⌉₊

variable {B B' c ε ν : ℝ} {N d : ℕ} {θ : Params}

theorem localX_lower (B : ℝ) : 50 * logb 2 B + 1 ≤ (localX B:ℝ) := by
  unfold localX
  push_cast
  exact add_le_add (Nat.le_ceil _) le_rfl

theorem localX_upper (hB : 1 ≤ B) : (localX B:ℝ) ≤ 50 * logb 2 B + 2 := by
  have hp := logb_nonneg (by norm_num : (1:ℝ)<2) hB
  have he := Nat.ceil_lt_add_one (show 0 ≤ 50 * logb 2 B by positivity)
  unfold localX
  push_cast
  linarith

theorem localX_atTop : Tendsto localX atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [(tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (n:ℝ))] with B h
  have hn : (n:ℝ) ≤ (localX B:ℝ) := by
    linarith [localX_lower B,Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hn

theorem localX_power (hB : 1 ≤ B) :
    2 * B^50 ≤ (2:ℝ)^(localX B) := by
  have hb := zero_lt_one.trans_le hB
  rw [← rpow_natCast (2:ℝ) (localX B), ← logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity),
    logb_mul (by norm_num) (by positivity),logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  push_cast
  linarith [localX_lower B]

theorem localX_card (hB : 1 ≤ B) (hN : (N:ℝ) ≤ B^50) : N ≤ 2^(localX B) := by
  have hu : (N:ℝ) ≤ (2:ℝ)^(localX B) :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) N]) (localX_power hB)
  exact_mod_cast hu

/-- The probability budget is slightly stronger than B^(-200). -/
theorem localX_rate (hB : 1 ≤ B) :
    (2:ℝ)^(-5*(localX B:ℝ)) ≤ B^(-250:ℝ) := by
  have hb := zero_lt_one.trans_le hB
  rw [← logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
    logb_rpow (by norm_num) (by norm_num),logb_rpow_eq_mul_logb_of_pos hb]
  linarith [localX_lower B]

theorem localLength_le (B c : ℝ) : c * localX B ≤ localLength B c := Nat.le_ceil _

structure LocalScale (B c : ℝ) (θ : Params) : Prop where
  large : 1 ≤ B
  exponent : Scale (localX B) (decay (1-θ.p))
  long : 2 * θ.c0 ≤ c * localX B

theorem profile_bounds (θ : Params) : 0 < 1-θ.p ∧ 1-θ.p < 1 :=
  ⟨by linarith [θ.p_half],by linarith [θ.p_pos]⟩

theorem eventually_localScale (θ : Params) (hc : 0 < c) :
    ∀ᶠ B : ℝ in atTop, LocalScale B c θ := by
  obtain ⟨h₁,h₂⟩ := profile_bounds θ
  have hlarge : ∀ᶠ B : ℝ in atTop, 2 * θ.c0 / c ≤ (localX B:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp localX_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1,
    localX_atTop.eventually (eventually_scale (decay_pos h₁ h₂)),hlarge] with B hB hx hb
  exact ⟨hB,hx,(div_le_iff₀' hc).mp hb⟩

theorem LocalScale.length (h : LocalScale B c θ) : 2 ≤ localLength B c := by
  have hl : (2:ℝ) ≤ localLength B c := by
    linarith [θ.c0_min,h.long,localLength_le B c]
  exact_mod_cast hl

theorem LocalScale.long_step (h : LocalScale B c θ) (he : 0 < ε) (he' : ε ≤ c/4)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ B^50) : Long ε θ d (localLength B c) := by
  refine ⟨hd,lt_of_lt_of_le (by decide : 0 < 2) h.length,?_⟩
  have hl : logb 2 (2 * d) ≤ (localX B:ℝ) := by
    rw [logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity),rpow_natCast]
    exact (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 2)).trans (localX_power h.large)
  unfold cutoff
  have h₁ := mul_le_mul_of_nonneg_left hl he.le
  have h₂ := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) (localX B))
  linarith [h.long,θ.c0_min,localLength_le B c]

theorem LocalScale.dyadic (h : LocalScale B c θ) (he : 0 < ε) (he' : ε ≤ c/4)
    (hb : 0 < B') (hb' : B' ≤ 2*B) :
    ε/2 * logb 2 B' ≤ localLength B c := by
  have hp := zero_lt_one.trans_le h.large
  have hl : logb 2 B' ≤ (localX B:ℝ) := by
    have hu := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hb hb'
    rw [logb_mul (by norm_num) hp.ne',logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hu
    linarith [localX_lower B,logb_nonneg (by norm_num : (1:ℝ)<2) h.large]
  refine le_trans ?_ (localLength_le B c)
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ε/2)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- The deterministic bound 2^(3ηX), with η = 2c, is below B^ν. -/
theorem local_size (hB : 2 ≤ B) (hc : 0 < c) (hν : 20000*c ≤ ν) :
    (2:ℝ)^(3 * (2*c) * localX B) ≤ B^ν := by
  have hb : 0 < B := by linarith
  have hlog : 1 ≤ logb 2 B := by
    simpa only [logb_self_eq_one (by norm_num : (1:ℝ)<2)] using
      logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) hB
  rw [← logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
    logb_rpow (by norm_num) (by norm_num),logb_rpow_eq_mul_logb_of_pos hb]
  have h₁ := mul_le_mul_of_nonneg_left (localX_upper (by linarith : 1 ≤ B)) hc.le
  have h₂ := mul_le_mul_of_nonneg_right hν (by linarith : 0 ≤ logb 2 B)
  linarith [mul_le_mul_of_nonneg_left hlog hc.le]

end
end CarrierCount

#print axioms CarrierCount.eventually_localScale
#print axioms CarrierCount.LocalScale.long_step
#print axioms CarrierCount.LocalScale.dyadic
#print axioms CarrierCount.local_size