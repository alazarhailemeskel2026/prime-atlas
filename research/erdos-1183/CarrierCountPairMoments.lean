import CarrierCountPairTests
import CarrierCountPairStop

/-!
# Weighted moments and per-site pair costs

The finite weight pays for the possible elementary failures by a
factor F to the power 0.2 in the moment estimate. The masked-site
probability is retained through Cauchy–Schwarz even on the tail and
on the simultaneous-deviation exception. No independence of those
events from the mask or from one another is needed.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν w A : ℝ} {P : Profile}
  {T D : Finset ℤ} {a u l : ℤ} {m M i j k N d : ℕ} {z : Signs} {b : Bool}
  {H : Candidate} {J : Finset H.carrier}

def tailCharge (u a : ℤ) (b : Bool) (ν : ℝ) (T : Finset ℤ) (k M : ℕ)
    (z : Signs) : ℝ :=
  if k < stop u a b ν k M z then pairCharge u a b ν T k M z else 0

theorem pair_nonneg (u a : ℤ) (b : Bool) (ν : ℝ) (T : Finset ℤ) (k M : ℕ)
    (z : Signs) : 0 ≤ pairCharge u a b ν T k M z :=
  mul_nonneg (rpow_nonneg (dyadic_pos _).le _) (by split <;> norm_num)

theorem tail_nonneg (u a : ℤ) (b : Bool) (ν : ℝ) (T : Finset ℤ) (k M : ℕ)
    (z : Signs) : 0 ≤ tailCharge u a b ν T k M z := by
  unfold tailCharge
  split
  · exact pair_nonneg _ _ _ _ _ _ _ _
  · exact le_rfl

theorem event_cauchy (hp : ∀ x, 0 ≤ P x ∧ P x ≤ 1) (D : Finset ℤ)
    (f : Signs → ℝ) (E : Signs → Prop) :
    siteMean P D (fun z => f z * (if E z then 1 else 0)) ≤
      √(siteMean P D (fun z => f z ^ 2)) * √(siteProb P D E) := by
  have he : (fun z => (if E z then (1:ℝ) else 0)^2) =
      (fun z => if E z then (1:ℝ) else 0) := by funext z; split <;> norm_num
  have h := siteMean_cauchy hp D f (fun z => if E z then 1 else 0)
  rw [he] at h
  exact h

private theorem sqrt_moment {x y F : ℝ} (hy : 0 < y) (hf : 1 ≤ F)
    (h : x ≤ 4 * y^(-4:ℝ) * F^(0.2:ℝ)) : √x ≤ 2 * y^(-2:ℝ) * F^(0.1:ℝ) := by
  have hf' := zero_lt_one.trans_le hf
  have he : 4 * y^(-4:ℝ) * F^(0.2:ℝ) = (2 * y^(-2:ℝ) * F^(0.1:ℝ))^2 := by
    rw [mul_pow,mul_pow,← rpow_mul_natCast hy.le,← rpow_mul_natCast hf'.le]
    norm_num
  exact (sqrt_le_sqrt (h.trans_eq he)).trans_eq (sqrt_sq (by positivity))

theorem weighted_indicator (hj : j ∈ Λ) (hf : S.elementary j P) :
    1 ≤ (dyadic j)^(-200:ℝ) * S.weight Λ P^(0.2:ℝ) := by
  have hw := DefectSystem.weight_of_enlarged hj (DefectSystem.elementary_enlarged hf)
  have he : (dyadic j)^((1000:ℕ)) ≤ S.weight Λ P := by
    unfold dyadic
    rw [← pow_mul, Nat.mul_comm]
    exact hw
  have h := rpow_le_rpow (pow_nonneg (dyadic_pos _).le _) he (by norm_num : (0:ℝ) ≤ 0.2)
  rw [← rpow_natCast_mul (dyadic_pos _).le,
    show ((1000:ℕ):ℝ) * 0.2 = 200 by norm_num] at h
  rw [rpow_neg (dyadic_pos _).le, le_inv_mul_iff₀ (rpow_pos_of_pos (dyadic_pos _) _),mul_one]
  exact h

variable (g : PairGrid S Λ c ν P T D a u m M)
include g

theorem PairGrid.weighted_structural (hj : m ≤ j) (hj' : j < M) :
    siteProb P D (fun z => ¬passes u a S.b ν j z) ≤
      (dyadic j)^(-200:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P)^(0.2:ℝ) := by
  by_cases he : S.elementary j (PilotTransfer.translate (u+a) P)
  · exact (prob_between g.prob D _).2.trans (weighted_indicator (g.band _ hj hj') he)
  · exact (g.structural hj hj' he).trans
      ((rpow_le_rpow_of_exponent_le (dyadic_one _) (by norm_num : (-250:ℝ) ≤ -200)).trans
        (le_mul_of_one_le_right (rpow_nonneg (dyadic_pos _).le _)
          (one_le_rpow (S.one_le_weight _ _) (by norm_num))))

theorem PairGrid.tailMoment (hk : m ≤ k) :
    siteMean P D (fun z =>
      (if k < stop u a S.b ν k M z then dyadic (stop u a S.b ν k M z)^(2*ν) else 0)^2) ≤
      4 * (dyadic k)^(-4:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P)^(0.2:ℝ) := by
  refine le_trans (siteMean_mono g.prob D ?_) (stop_moment g.prob
    (show 4*ν ≤ 1 by linarith [g.tiny])
    (rpow_nonneg (zero_le_one.trans (S.one_le_weight _ _)) _)
    (fun i hi hi' => g.weighted_structural (hk.trans hi) hi'))
  intro z
  split
  · rw [← rpow_mul_natCast (dyadic_pos _).le,show 2*ν*((2:ℕ):ℝ) = 4*ν by push_cast; ring]
  · norm_num

theorem PairGrid.tailMean (hk : m ≤ k) :
    siteMean P D (tailCharge u a S.b ν T k M) ≤
      2 * (dyadic k)^(-2:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P)^(0.1:ℝ) *
        √(maskProduct P T S.b u) := by
  let f := fun z => if k < stop u a S.b ν k M z
    then dyadic (stop u a S.b ν k M z)^(2*ν) else 0
  have h := event_cauchy g.prob D f (fun z => masked T S.b z u)
  rw [g.hit] at h
  refine le_trans (siteMean_mono g.prob D ?_) (h.trans (mul_le_mul_of_nonneg_right
    (sqrt_moment (dyadic_pos _) (S.one_le_weight _ _) (g.tailMoment hk)) (sqrt_nonneg _)))
  intro z
  unfold tailCharge pairCharge f
  split <;> simp

theorem PairGrid.baseMean (E : Signs → Prop) :
    siteMean P D (fun z =>
      (if E z then (1:ℝ) else 0) * (if masked T S.b z u then 1 else 0)) ≤
      √(siteProb P D E) * √(maskProduct P T S.b u) := by
  have h := event_cauchy g.prob D (fun z => if E z then 1 else 0)
    (fun z => masked T S.b z u)
  have he : (fun z => (if E z then (1:ℝ) else 0)^2) =
      (fun z => if E z then (1:ℝ) else 0) := by funext z; split <;> norm_num
  rw [he,g.hit] at h
  exact h

theorem PairGrid.pairMean (hk : m ≤ k) :
    siteMean P D (pairCharge u a S.b ν T k M) ≤
      3 * (dyadic k)^(2*ν) * S.weight Λ (PilotTransfer.translate (u+a) P)^(0.1:ℝ) *
        √(maskProduct P T S.b u) := by
  have hb : siteMean P D (fun z => if masked T S.b z u then 1 else 0) ≤
      √(maskProduct P T S.b u) := by
    have hv := event_cauchy g.prob D (fun _ => 1) (fun z => masked T S.b z u)
    rw [g.hit] at hv
    simpa only [one_mul,one_pow,siteMean_const,sqrt_one] using hv
  let B := dyadic k
  have h₀ : 0 < B := dyadic_pos _
  have h₁ : 1 ≤ B := dyadic_one _
  have hF := S.one_le_weight Λ (PilotTransfer.translate (u+a) P)
  have hsmall : B^(-2:ℝ) ≤ B^(2*ν) :=
    rpow_le_rpow_of_exponent_le h₁ (by linarith [g.params.pos])
  have hbase := mul_le_mul_of_nonneg_left hb (rpow_nonneg h₀.le (2*ν))
  calc
    _ ≤ siteMean P D (fun z => tailCharge u a S.b ν T k M z +
        B^(2*ν) * (if masked T S.b z u then 1 else 0)) := by
      apply siteMean_mono g.prob
      intro z
      unfold tailCharge
      split
      · exact le_add_of_nonneg_right (mul_nonneg (rpow_nonneg h₀.le _) (by split <;> norm_num))
      next hn =>
        have he := le_antisymm (le_of_not_gt hn) stop_lower
        rw [zero_add,pairCharge,he]
    _ ≤ _ := by
      rw [siteMean_add,siteMean_const_mul]
      refine (add_le_add (g.tailMean hk) hbase).trans ?_
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      have hf := one_le_rpow hF (by norm_num : (0:ℝ) ≤ 0.1)
      have ht := mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hf)
      have hh := le_mul_of_one_le_right (rpow_nonneg h₀.le (2*ν)) hf
      unfold B at *
      linarith

theorem PairGrid.markedMean (hk : m ≤ k) (hk' : k < M)
    (hw : (dyadic k)^(-0.001:ℝ) ≤ w)
    (ht : (T.card:ℝ) ≤ (dyadic k)^(0.0005:ℝ))
    (hbad : ¬S.bad Λ k (PilotTransfer.translate (u+a) P)) :
    siteMean P D (removedCharge S Λ P T a u ν w k M) ≤
      3 * (dyadic k)^(-2:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P)^(0.1:ℝ) *
        √(maskProduct P T S.b u) := by
  let B := dyadic k
  have hp : 0 < B := dyadic_pos _
  let E := PilotTransfer.exceptional P T u S.b (dyadic_one k)
  have hb : √(siteProb P D E) ≤ B^(-100:ℝ) := by
    have hh : siteProb P D E ≤ (B^(-100:ℝ))^2 := by
      rw [← rpow_mul_natCast hp.le,show (-100:ℝ)*((2:ℕ):ℝ) = -200 by norm_num]
      exact g.deviation hk hk' ht
    exact (sqrt_le_sqrt hh).trans_eq (sqrt_sq (rpow_nonneg hp.le _))
  have hF := one_le_rpow (S.one_le_weight Λ (PilotTransfer.translate (u+a) P))
    (by norm_num : (0:ℝ) ≤ 0.1)
  have h₁ : B^(2*ν) * B^(-100:ℝ) ≤ B^(-2:ℝ) := by
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le (dyadic_one _) (by linarith [g.tiny])
  have h₂ := h₁.trans (le_mul_of_one_le_right (rpow_nonneg hp.le _) hF)
  have h₃ := mul_le_mul_of_nonneg_left ((g.baseMean E).trans
    (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _))) (rpow_nonneg hp.le (2*ν))
  rw [← mul_assoc] at h₃
  calc
    _ ≤ siteMean P D (fun z => tailCharge u a S.b ν T k M z +
        B^(2*ν) * ((if E z then 1 else 0) * (if masked T S.b z u then 1 else 0))) := by
      apply siteMean_mono g.prob
      intro z
      have hn : 0 ≤ B^(2*ν) * ((if E z then 1 else 0) *
          (if masked T S.b z u then 1 else 0)) :=
        mul_nonneg (rpow_nonneg hp.le _) (mul_nonneg (by split <;> norm_num)
          (by split <;> norm_num))
      unfold removedCharge
      split
      next h =>
        by_cases hv : k < stop u a S.b ν k M z
        · rw [tailCharge,if_pos hv]
          exact le_add_of_nonneg_right hn
        · unfold dropPair at h
          have he : E z := ((h.resolve_left hw.not_gt).resolve_left hbad).resolve_left hv
          have hh := le_antisymm (le_of_not_gt hv) stop_lower
          rw [tailCharge,if_neg hv,zero_add,if_pos he,one_mul,pairCharge,hh]
      next => exact add_nonneg (tail_nonneg _ _ _ _ _ _ _ _) hn
    _ ≤ _ := by
      rw [siteMean_add,siteMean_const_mul]
      refine (add_le_add (g.tailMean hk) (h₃.trans
        (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)))).trans ?_
      unfold B
      exact le_of_eq (by ring)

end
end CarrierCount

#print axioms CarrierCount.PairGrid.tailMoment
#print axioms CarrierCount.PairGrid.tailMean
#print axioms CarrierCount.PairGrid.pairMean
#print axioms CarrierCount.PairGrid.markedMean