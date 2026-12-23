import WeightStabilitySharp
import MaskInductionSavings

/-!
# Progression stability and excess for integer masks

The support in the mask is the unshifted rank support of the
weighted candidate H. It always contains zero. The stability
constant is uniform in H, including the empty poset. We use
the sharp stability theorem on the natural support and transport
the chosen longest progression to the integer mask.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {H : Candidate} {T : Finset ℤ} {k l d D : ℕ} {a b : ℤ}

theorem supp_size (H : Candidate) : (supp H).card ≤ H.size := by
  rw [supp_card]
  exact (WeightedPoset.support_bounds H.weight H.positive).2.1

theorem supp_nonneg (hb : b ∈ supp H) : 0 ≤ b := by
  obtain ⟨n, _, rfl⟩ := mem_image.mp hb
  exact Int.natCast_nonneg _

/-- The excess E of the enlarged mask over k + log₂ h. -/
def excess (T : Finset ℤ) (H : Candidate) (k : ℕ) : ℝ :=
  ((maskSum T (supp H)).card : ℝ) - k - height H

theorem growth_support (ht : Run T k a d) (hk : 0 < k) (H : Candidate) :
    T.card + (supp H).card ≤ (maskSum T (supp H)).card + 1 :=
  sum_lower ⟨a, ht.first hk⟩ ⟨0, supp_zero H⟩

theorem excess_bound (ht : Run T k a d) (hk : 0 < k) (H : Candidate) :
    ((T.card-k : ℕ) : ℝ) + deficit H - 1 ≤ excess T H k ∧
    ((T.card-k : ℕ) : ℝ) ≤ excess T H k := by
  have h : (T.card : ℝ) + (supp H).card ≤ (maskSum T (supp H)).card + (1 : ℝ) := by
    exact_mod_cast growth_support ht hk H
  have hd := deficit_ge_one H
  rw [Nat.cast_sub ht.card]
  unfold excess
  unfold deficit at *
  constructor <;> linarith only [h, hd]

/-- The coefficient used in applying stability. -/
def rate (θ : Params) : ℝ := sigma θ / 100

theorem rate_pos (θ : Params) : 0 < rate θ := div_pos (sigma_pos θ) (by norm_num)

theorem rate_bound (θ : Params) : rate θ ≤ xi θ / 32 := by
  unfold rate sigma rho
  linarith only [xi_pos θ]

theorem rate_one (θ : Params) : rate θ ≤ 1 := by
  linarith only [rate_bound θ, xi_le_one θ]

/-- The support run is longest in the integer model as well. -/
structure StableRun (θ : Params) (C : ℝ) (H : Candidate) (b : ℤ) (D l : ℕ) : Prop where
  pos : 0 < l
  run : Run (supp H) l b D
  longest : ∀ n, HasRun (supp H) n → n ≤ l
  bound : height H ≤ (l : ℝ) + rate θ * ((supp H).card - (l : ℝ)) + C

theorem stability (θ : Params) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ H : Candidate, ∃ b D l, StableRun θ C H b D l := by
  obtain ⟨C, hc, hst⟩ := WeightStabilitySharp.stability (rate θ) (rate_pos θ)
  refine ⟨C, hc, ?_⟩
  intro H
  obtain ⟨b, D, l, hp⟩ := WeightEqual.longest_exists (WeightedPoset.support H.weight)
  have hl : 0 < l := by
    refine hp.2.2 0 1 1 Nat.zero_lt_one ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := WeightEqual.mem_prog.mp hx
    simpa only [show i = 0 by omega, zero_mul, zero_add] using
      (WeightedPoset.support_endpoints H.weight).1
  refine ⟨b, D, l, hl, ⟨hp.1, ?_⟩, ?_, ?_⟩
  · intro i hi
    exact mem_image.mpr ⟨_, hp.2.1 (WeightEqual.mem_prog.mpr ⟨i, hi, rfl⟩), by simp⟩
  · rintro n ⟨c, d, hr⟩
    by_cases hn : 0 < n
    · obtain ⟨v, _, hv⟩ := mem_image.mp (hr.first hn)
      apply hp.2.2 v d n hr.1
      intro x hx
      obtain ⟨i, hi, rfl⟩ := WeightEqual.mem_prog.mp hx
      obtain ⟨w, hw, he⟩ := mem_image.mp (hr.2 i hi)
      rw [← hv] at he
      have eq : w = v + i*d := by exact_mod_cast he
      exact eq ▸ hw
    · omega
  · rw [supp_card]
    exact hst H.carrier H.weight H.positive _ _ _ hp

#print axioms growth_support
#print axioms excess_bound
#print axioms stability
end SumsetModerate
