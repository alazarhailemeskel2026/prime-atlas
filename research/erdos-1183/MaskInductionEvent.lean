import MaskInductionModerate
import SumsetModerateWindows

/-!
# Success hypotheses for a moderate progression

The simultaneous test and the small active factors are required for
the pointwise argument only. The size of the shift mask is derived
from the lower bound on the progression weight, uniformly at all
sufficiently large steps.
-/

set_option autoImplicit false
open Finset PilotTransfer Filter Real
open scoped Classical
noncomputable section

namespace MaskInduction

def OnSuccess (A : DefectSystem) (Λ : Finset ℕ) (P : Profile) (K d₀ : ℕ)
    (C : ℝ) : Prop :=
  ∀ (T : Finset ℤ) (a : ℤ) (d k : ℕ) (I : Window),
    Run T k a d → K ≤ k → d₀ < d → d < I.n → I.n ≤ d^41 →
    I.n ≤ 2*A.R+1 → apSpan d k ≤ 2*A.R+1 → d^100 ≤ A.R →
    (d:ℝ)^(-0.001:ℝ) < progCost A.θ k T.card → A.CleanOn Λ d (I.l+a) I.n P →
    ∀ (w : Signs), SumsetModerate.Simultaneous P T A.b w I a d →
      ∀ H : Candidate, H.Admissible I.l I.n (masked T A.b w) →
        (∀ t ≤ Fintype.card H.carrier,
          (LevelProduct.J (WeightedLevel.U H.carrier t):ℝ) ≤ (d:ℝ)^(1/10^10:ℝ)) →
        (H.size:ℝ) ≤ C * progCost A.θ k T.card * I.n

theorem small_log {C v : ℝ} (hc : 0 < C) (hv : 0 < v) :
    ∀ᶠ d : ℕ in atTop, C * log (d:ℝ) ≤ (d:ℝ)^v := by
  let r := v/2
  have hr : 0 < r := half_pos hv
  have ht : Tendsto (fun d : ℕ => (d:ℝ)^r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (C/r))] with d hd ht
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hlog := log_le_sub_one_of_pos (rpow_pos_of_pos hp r)
  rw [log_rpow hp] at hlog
  have hh : r * log (d:ℝ) ≤ (d:ℝ)^r := hlog.trans (sub_le_self _ zero_le_one)
  calc
    _ = C/r * (r * log (d:ℝ)) := by field_simp
    _ ≤ C/r * (d:ℝ)^r := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (d:ℝ)^r * (d:ℝ)^r := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [← rpow_add hp,show r+r=v from add_halves v]


theorem mask_card_of_decay (θ : Params) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, (d:ℝ)^(-0.001:ℝ) ≤ decay (sigma θ) s →
      (s:ℝ) ≤ (d:ℝ)^v := by
  have hp := mul_pos (sigma_pos θ) (log_pos (by norm_num : (1:ℝ)<2))
  have hh := small_log (div_pos (by norm_num : (0:ℝ)<0.001) hp) hv
  filter_upwards [eventually_gt_atTop 0,hh] with d hd hh
  intro s hs
  have hl := log_le_log (rpow_pos_of_pos (Nat.cast_pos.mpr hd) _) hs
  rw [decay,log_rpow (Nat.cast_pos.mpr hd),log_rpow (by norm_num)] at hl
  refine le_trans ?_ hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [hl]

theorem mask_card (θ : Params) :
    ∀ᶠ d : ℕ in atTop, ∀ k s : ℕ, (d:ℝ)^(-0.001:ℝ) < progCost θ k s →
      (s:ℝ) ≤ (d:ℝ)^(2/10^10:ℝ) := by
  filter_upwards [mask_card_of_decay θ (by norm_num : (0:ℝ)<2/10^10)] with d hd
  exact fun k s h => hd s (h.le.trans (prog_simple θ k s))

theorem exp_small : ∀ᶠ d : ℕ in atTop,
    exp (-((d:ℝ)^(0.04:ℝ))) ≤ (d:ℝ)^(-250:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,small_log (by norm_num : (0:ℝ)<250)
    (by norm_num : (0:ℝ)<0.04)] with d hd hh
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hd) (-250:ℝ),Real.exp_le_exp]
  linarith only [hh]

#print axioms small_log
#print axioms mask_card_of_decay
#print axioms mask_card
#print axioms exp_small
end MaskInduction
