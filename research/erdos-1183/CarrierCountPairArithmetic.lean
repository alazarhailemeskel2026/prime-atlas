import CarrierCountPairDefs

/-!
# Power savings for active-level costs

Three spare powers of the progression or mask cost pay for the
scale whenever that cost is small. At a bad center its explicit
reference weight pays instead. The tail of the last failed scale
already carries a power saving before either payment.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν w A : ℝ} {P : Profile}
  {T D : Finset ℤ} {a u l : ℤ} {m M i j k N d : ℕ} {z : Signs} {b : Bool}
  {H : Candidate} {J : Finset H.carrier}

variable {L F e s t p X : ℝ}

theorem dyadic_cast (k : ℕ) : (((2^k):ℕ):ℝ) = dyadic k := by
  simp [dyadic]

theorem dyadic_weight (hk : k ∈ Λ) (h : S.bad Λ k P) :
    (dyadic k)^1000 ≤ S.weight Λ P := by
  unfold dyadic
  rw [← pow_mul, Nat.mul_comm]
  exact DefectSystem.weight_of_bad hk h

theorem pair_sqrt (ha : 1 ≤ A) (hl : 1 ≤ L) (hf : 1 ≤ F)
    (h : p ≤ A * w^8 * L^(8*e) * F^(0.1:ℝ)) :
    √p ≤ √A * w^4 * L^(4*e) * F^(0.05:ℝ) := by
  have ha' := zero_le_one.trans ha
  have hl' := zero_lt_one.trans_le hl
  have hf' := zero_lt_one.trans_le hf
  have he : A * w^8 * L^(8*e) * F^(0.1:ℝ) =
      (√A * w^4 * L^(4*e) * F^(0.05:ℝ))^2 := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt ha',← pow_mul,← rpow_mul_natCast hl'.le,
      ← rpow_mul_natCast hf'.le]
    push_cast
    rw [show 4*e*2 = 8*e by ring,show (0.05:ℝ)*2 = 0.1 by norm_num]
  exact (sqrt_le_sqrt (h.trans_eq he)).trans_eq (sqrt_sq (by positivity))

private theorem payment (hl : 1 ≤ L) (hf : 1 ≤ F) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hs : s ≤ 0.003)
    (hc : s ≤ 0 ∨ w ≤ L^(-0.001:ℝ) ∨ L^1000 ≤ F) :
    L^s * w^3 * F^(0.15:ℝ) ≤ F := by
  have hl' := zero_lt_one.trans_le hl
  have hf' := zero_lt_one.trans_le hf
  have hh : L^s * w^3 ≤ F^(0.001:ℝ) := by
    rcases hc with h | h | h
    · exact (mul_le_of_le_one_right (rpow_nonneg hl'.le _) (pow_le_one₀ hw hw')).trans
        ((rpow_le_one_of_one_le_of_nonpos hl h).trans (one_le_rpow hf (by norm_num)))
    · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h 3)
        (rpow_nonneg hl'.le s)).trans (le_trans ?_ (one_le_rpow hf (by norm_num)))
      rw [← rpow_mul_natCast hl'.le,← rpow_add hl']
      apply rpow_le_one_of_one_le_of_nonpos hl
      push_cast
      linarith
    · have hL := rpow_le_rpow (pow_nonneg hl'.le _) h (by norm_num : (0:ℝ) ≤ 0.001)
      rw [← rpow_natCast_mul hl'.le, show ((1000:ℕ):ℝ)*0.001 = 1 by norm_num,rpow_one] at hL
      exact (mul_le_of_le_one_right (rpow_nonneg hl'.le _) (pow_le_one₀ hw hw')).trans
        (((rpow_le_rpow_of_exponent_le hl (show s ≤ 1 by linarith)).trans_eq (rpow_one _)).trans hL)
  refine (mul_le_mul_of_nonneg_right hh (rpow_nonneg hf'.le _)).trans ?_
  rw [← rpow_add hf']
  exact (rpow_le_rpow_of_exponent_le hf (by norm_num : (0.001:ℝ)+0.15 ≤ 1)).trans_eq
    (rpow_one _)

theorem PairInput.paid (h : PairInput S P Λ T a d A w) (ha : 1 ≤ A)
    (hl : 1 ≤ L) (hd : (d:ℝ) ≤ L)
    (hs : s+4*S.ε-t ≤ 0.003)
    (hc : s+4*S.ε-t ≤ 0 ∨ w ≤ L^(-0.001:ℝ) ∨
      L^1000 ≤ S.weight Λ (PilotTransfer.translate (u+a) P))
    (hx : X ≤ 3 * L^s * S.weight Λ (PilotTransfer.translate (u+a) P)^(0.1:ℝ) *
      √(maskProduct P T S.b u)) :
    X ≤ 10000 * √A * w * L^t * S.weight Λ (PilotTransfer.translate (u+a) P) := by
  let F := S.weight Λ (PilotTransfer.translate (u+a) P)
  have hf : 1 ≤ F := S.one_le_weight _ _
  have hf' := zero_lt_one.trans_le hf
  have hl' := zero_lt_one.trans_le hl
  have ha' := zero_lt_one.trans_le ha
  have hw := h.cost
  have hm : maskProduct P T S.b u ≤ A*w^8 * L^(8*S.ε) * F^(0.1:ℝ) :=
    (h.general u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (Nat.cast_nonneg _) hd (mul_nonneg (by norm_num) S.ε_pos.le))
      (by positivity)) (rpow_nonneg hf'.le _))
  have hg := payment hl hf h.cost h.cost_le hs hc
  have hh : L^t * L^(s+4*S.ε-t) = L^s * L^(4*S.ε) := by
    rw [← rpow_add hl',← rpow_add hl']
    congr 1
    ring
  have hF : F^(0.15:ℝ) = F^(0.1:ℝ) * F^(0.05:ℝ) := by
    rw [← rpow_add hf']
    norm_num
  calc
    X ≤ 3 * L^s * F^(0.1:ℝ) * (√A * w^4 * L^(4*S.ε) * F^(0.05:ℝ)) :=
      hx.trans (mul_le_mul_of_nonneg_left (pair_sqrt ha hl hf hm) (by positivity))
    _ = 3 * √A * w * L^t * (L^(s+4*S.ε-t)*w^3 * F^(0.15:ℝ)) := by
      rw [hF]
      calc
        _ = 3 * √A * w^4 * (L^s * L^(4*S.ε)) * (F^(0.1:ℝ) * F^(0.05:ℝ)) := by ring
        _ = _ := by rw [← hh]; ring
    _ ≤ 3 * √A * w * L^t * F := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ 10000 * √A * w * L^t * F := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by norm_num) (sqrt_nonneg _)) hw) (by positivity)) hf'.le

end
end CarrierCount

#print axioms CarrierCount.PairInput.paid