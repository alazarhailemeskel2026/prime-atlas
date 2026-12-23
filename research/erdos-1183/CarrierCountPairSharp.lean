import CarrierCountPairMoments
import CarrierCountPairArithmetic

/-!
# The additive moment and the unsummed pair estimate

Start the last-failure argument above both the assigned scale and
the one-thousandth power of the weight. All elementary defects then
vanish on the remaining finite band. This preserves the additive
expression in the pair-cost estimate before any powers are traded
for the summable bounds.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν w A : ℝ} {P : Profile}
  {T D : Finset ℤ} {a u l : ℤ} {m M i j k N d : ℕ} {z : Signs} {b : Bool}
  {H : Candidate} {J : Finset H.carrier}

theorem stop_mono (h : k ≤ j) : stop u a b ν k M z ≤ stop u a b ν j M z := by
  by_contra! hn
  have ht := h.trans (stop_lower (u := u) (a := a) (b := b) (ν := ν) (M := M) (z := z))
  obtain ⟨i,hi,hp,he⟩ := stop_last (ht.trans_lt hn)
  exact hp (stop_passes (show stop u a b ν j M z ≤ i by omega) (mem_Ico.mp hi).2)

variable (g : PairGrid S Λ c ν P T D a u m M)
include g

theorem PairGrid.clean_moment (hk : m ≤ k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 10)
    (hc : ∀ i, k ≤ i → i < M → ¬S.elementary i (PilotTransfer.translate (u+a) P)) :
    siteMean P D (fun z => (dyadic (stop u a S.b ν k M z))^t) ≤ 2049 * (dyadic k)^t := by
  have h := stop_clean_tail g.prob ht' (fun i hi hi' =>
    g.structural (hk.trans hi) hi' (hc i hi hi'))
  calc
    _ ≤ siteMean P D (fun z => (dyadic k)^t +
        (if k < stop u a S.b ν k M z then dyadic (stop u a S.b ν k M z)^t else 0)) := by
      apply siteMean_mono g.prob
      intro z
      split
      · exact le_add_of_nonneg_left (rpow_nonneg (dyadic_pos _).le _)
      next hn => rw [add_zero,le_antisymm (le_of_not_gt hn) stop_lower]
    _ ≤ _ := by
      rw [siteMean_add,siteMean_const]
      exact (add_le_add le_rfl h).trans (by
        linarith [rpow_le_rpow_of_exponent_le (dyadic_one k) (by linarith : (-200:ℝ) ≤ t)])

theorem PairGrid.additive_moment (hk : m ≤ k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 10) :
    siteMean P D (fun z => (dyadic (stop u a S.b ν k M z))^t) ≤
      (2049*1024) * (dyadic k + S.weight Λ (PilotTransfer.translate (u+a) P)^((1:ℝ)/1000))^t := by
  let F := S.weight Λ (PilotTransfer.translate (u+a) P)
  let Y := dyadic k + F^((1:ℝ)/1000)
  let j := max k (weightOffset F)
  have hf : 1 ≤ F := S.one_le_weight _ _
  have hf' := zero_lt_one.trans_le hf
  have h₀ := dyadic_pos k
  have hy : 0 < Y := by unfold Y; positivity
  have hj : k ≤ j := le_max_left _ _
  have hb : dyadic j ≤ 2 * Y := by
    unfold j Y
    rcases le_total k (weightOffset F) with h | h
    · rw [max_eq_right h]
      linarith [offset_upper hf]
    · rw [max_eq_left h]
      linarith [rpow_pos_of_pos hf' ((1:ℝ)/1000)]
  have hh := g.clean_moment (hk.trans hj) ht ht' (fun i hi hi' =>
    clean_above_weight (g.band i ((hk.trans hj).trans hi) hi')
      ((show weightOffset F ≤ j from le_max_right _ _).trans hi))
  refine le_trans (siteMean_mono g.prob D ?_) (hh.trans ?_)
  · intro z
    exact rpow_le_rpow (dyadic_pos _).le (dyadic_mono (stop_mono hj)) ht
  · have hp : (2:ℝ)^t ≤ 1024 := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht').trans_eq ?_
      rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,rpow_natCast]
      norm_num
    have h := rpow_le_rpow (dyadic_pos _).le hb ht
    rw [mul_rpow (by norm_num) hy.le] at h
    change 2049 * dyadic j ^ t ≤ (2049*1024) * Y ^ t
    linarith [mul_le_mul_of_nonneg_right hp (rpow_nonneg hy.le t)]
theorem PairGrid.pair_cost (hk : m ≤ k)
    (h : PairInput S P Λ T a (2^k) A w) (ha : 1 ≤ A) :
    siteMean P D (pairCharge u a S.b ν T k M) ≤
      1500 * √A * (dyadic k + S.weight Λ (PilotTransfer.translate (u+a) P)^((1:ℝ)/1000))^(2*ν)
        * w^4 * (dyadic k)^(4*S.ε) * S.weight Λ (PilotTransfer.translate (u+a) P)^(0.05:ℝ) := by
  let F := S.weight Λ (PilotTransfer.translate (u+a) P)
  let Y := dyadic k + F^((1:ℝ)/1000)
  let f := fun z => dyadic (stop u a S.b ν k M z)^(2*ν)
  have hf : 1 ≤ F := S.one_le_weight _ _
  have hf' := zero_lt_one.trans_le hf
  have h₀ := dyadic_pos k
  have hy : 0 < Y := by unfold Y; positivity
  have hs : siteMean P D (fun z => f z ^ 2) ≤ (1500 * Y^(2*ν))^2 := by
    have he : (fun z => f z ^ 2) = fun z => dyadic (stop u a S.b ν k M z)^(4*ν) := by
      funext z
      unfold f
      rw [← rpow_mul_natCast (dyadic_pos _).le,show 2*ν*((2:ℕ):ℝ) = 4*ν by push_cast; ring]
    rw [he,mul_pow,← rpow_mul_natCast hy.le,show 2*ν*((2:ℕ):ℝ) = 4*ν by push_cast; ring]
    exact (g.additive_moment hk (by linarith [g.params.pos] : 0 ≤ 4*ν)
      (by linarith [g.tiny])).trans (mul_le_mul_of_nonneg_right (by norm_num)
        (rpow_nonneg hy.le _))
  have h₁ := (sqrt_le_sqrt hs).trans_eq (sqrt_sq (by positivity))
  have hp := h.general u
  rw [dyadic_cast] at hp
  have h₂ := pair_sqrt ha (dyadic_one k) hf hp
  have hc := event_cauchy g.prob D f (fun z => masked T S.b z u)
  rw [g.hit] at hc
  refine (hc.trans (mul_le_mul h₁ h₂ (sqrt_nonneg _) (by positivity))).trans ?_
  unfold Y F
  exact le_of_eq (by ring)

end
end CarrierCount

#print axioms CarrierCount.PairGrid.clean_moment
#print axioms CarrierCount.PairGrid.additive_moment
#print axioms CarrierCount.PairGrid.pair_cost