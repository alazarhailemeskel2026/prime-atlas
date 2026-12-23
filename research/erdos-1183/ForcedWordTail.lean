import ForcedWordJoint
import LocalDeletionScales
import WindowMomentOrigins

/-!
# The probability estimate for long tests

Only medium lengths call the stage argument. The input StageTail is its
exceptional probability for the chosen halves in one array. The exponent
1.05 is fixed and the rate β is uniform. Above 2h, and at small steps
past the cutoff, no exceptional probability is needed. The output uses
the exact long-test and start-mean definitions of the transfer.
-/

set_option autoImplicit false
open Finset Real Filter PilotTransfer WindowMoment
open LocalDeletion.Marker.Scale (dominate)
open scoped Classical
noncomputable section

namespace ForcedWord

variable {Ω Y L : Type} {N m x d k : ℕ} {c : Config} {θ : Params}
  {p A ε β : ℝ} {μ : Law Ω} {ν : Law Y} {s : Ω → Sign}
  {ξ : Y → Effect} {slow : ℕ → L}

def exception (β : ℝ) (m : ℕ) := exp (-β * (m:ℝ) ^ (105/100:ℝ))

/-- The stage exception is allowed to be different for each array.
Only a single word is requested by each long test. -/
def StageTail (c : Config) (N : ℕ) (slow : ℕ → L)
    (μ : Law Ω) (s : Ω → Sign) (β : ℝ) : Prop :=
  ∀ {m x d k}, c.start ≤ m → AtScale m d → Inside N x d k →
    2*c.t m ≤ k → k < 2*c.h m →
    μ.prob (fun w => ¬Halves c slow (s w) m x d k) ≤ exception β m

theorem StageTail.of_event (h : ∀ {m x d k}, c.start ≤ m → AtScale m d →
    Inside N x d k → 2*c.t m ≤ k → k < 2*c.h m →
      ∃ E : Ω → Prop, μ.prob (fun w => ¬E w) ≤ exception β m ∧
        ∀ w ∈ μ.support, E w → Halves c slow (s w) m x d k) :
    StageTail c N slow μ s β := by
  intro m x d k hm hd hf hk ht
  obtain ⟨E, hp, he⟩ := h hm hd hf hk ht
  refine le_trans ?_ hp
  apply Law.mono
  intro w hw
  by_cases hE : E w
  · simp [ind, he w hw hE, hE]
  · unfold ind
    rw [if_pos hE]
    split <;> norm_num

/-- Uniform constants on the range where the scale and the length
differ by at most the fixed multiplier 2B. -/
structure Decay (c : Config) (β : ℝ) (K : ℕ → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ K a
  bound : ∀ a m k, k ≤ 2*c.h m → (2:ℝ) ^ (a*k) * exception β m ≤ K a

theorem decay_exists (c : Config) (hβ : 0 < β) : ∃ K, Decay c β K := by
  have hs (a : ℕ) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      log 2 * (a * (2 * (c.B:ℝ))) * (m:ℝ) ≤ β * (m:ℝ) ^ (105/100:ℝ) := by
    have h := dominate (by norm_num : (1:ℝ) < 105/100)
      (log 2 * (a * (2 * (c.B:ℝ)))) hβ
    simpa only [Real.rpow_one] using
      eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  choose M hM using hs
  let K := fun a : ℕ => (2:ℝ) ^ (a*(2*c.h (M a)))
  have hk (a : ℕ) : 1 ≤ K a := one_le_pow₀ (by norm_num)
  refine ⟨K, fun a => zero_le_one.trans (hk a), ?_⟩
  intro a m k hu
  by_cases hm : M a ≤ m
  · refine le_trans ?_ (hk a)
    have hv : (k:ℝ) ≤ 2 * (c.B:ℝ) * m := by
      have hu' : k ≤ 2 * c.B * m := by simpa only [Config.h, Nat.mul_assoc] using hu
      exact_mod_cast hu'
    have hh := mul_le_mul_of_nonneg_left hv
      (mul_nonneg (log_pos (by norm_num : (1:ℝ) < 2)).le (Nat.cast_nonneg a))
    rw [exception, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      ← exp_add, Real.exp_le_one_iff, Nat.cast_mul]
    linarith [hM a m hm]
  · have h₁ : exception β m ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    refine (mul_le_of_le_one_right (by positivity) h₁).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left a (hu.trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c.B (le_of_not_ge hm)))))

theorem Supports.long_bound (H : Supports c N slow p ν ξ)
    (hp : p^2 ≤ 1) (hq : Strong p θ.p A) (hc : Cutoffs c ε θ)
    (htail : StageTail c N slow μ s β) (hdec : Decay c β θ.longConst)
    (ht : Long ε θ d k) (hfit : Inside N x d k) (b : Bool) (a : ℕ) :
    (2:ℝ) ^ (a*k) * (pilot μ ν s ξ θ.p).prob (longFailure A b d k x) ≤ θ.longConst a := by
  by_cases hs : d ≤ c.smallLimit
  · rw [H.small_zero μ s hq ht.1 hs hfit (hc.base_le ht) b, mul_zero]
    exact hdec.nonneg _
  · obtain ⟨hm, hd⟩ := scale_of_large (show 0 < c.start by have := c.start_large; omega)
      (lt_of_not_ge hs)
    have hk := hc.twice_t hd ht
    have he := H.scaled_prob μ s hp hq hm hd hfit hk b
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    by_cases hu : k < 2*c.h (Nat.clog 2 d)
    · simp only [hu, true_and]
      exact (mul_le_mul_of_nonneg_left (htail hm hd hfit hk hu) (by positivity)).trans
        (hdec.bound _ _ _ hu.le)
    · simp [hu, Law.prob, Law.expect, ind, hdec.nonneg]

/-- The pointwise estimates imply the complete long clause of
ExperimentBounds, uniformly at each N, including the empty interval. -/
theorem long_limit (X : ℕ → Pilot)
    (h : ∀ (N x d k : ℕ), Long ε θ d k → Inside N x d k → ∀ (b : Bool) (a : ℕ),
      (2:ℝ) ^ (a*k) * (X N).prob (longFailure A b d k x) ≤ θ.longConst a) :
    ∀ (b : Bool) (d k : ℕ), Long ε θ d k → ∀ a : ℕ, 0 < a →
      UpperLimit (fun N => (2:ℝ) ^ (a*k) *
        startMean (X N) N (apSpan d k) (longFailure A b d k)) (θ.longConst a) := by
  intro b d k ht a _ δ' hδ
  refine ⟨0, ?_⟩
  intro N _
  refine le_trans ?_ (le_add_of_nonneg_right hδ.le)
  have h₂ : 0 < (2:ℝ)^(a*k) := by positivity
  have hlocal : ∀ x ∈ range N, x + apSpan d k ≤ N → x ∉ (∅ : Finset ℕ) →
      (X N).prob (longFailure A b d k x) ≤ θ.longConst a / (2:ℝ) ^ (a*k) := by
    intro x _ hf _
    rw [le_div_iff₀ h₂, mul_comm]
    exact h _ _ _ _ ht (inside_of_span hf) b a
  have he := start_mean_le (X := X N) (span := apSpan d k) (F := longFailure A b d k)
    ∅ (div_nonneg (θ.long_nonneg a) h₂.le) hlocal
  rw [card_empty, Nat.cast_zero, zero_div, add_zero] at he
  simpa only [mul_comm _ ((2:ℝ)^(a*k))] using (le_div_iff₀ h₂).mp he

#print axioms StageTail.of_event
#print axioms decay_exists
#print axioms Supports.long_bound
#print axioms long_limit

end ForcedWord
