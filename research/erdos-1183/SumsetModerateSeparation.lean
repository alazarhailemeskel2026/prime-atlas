import SumsetModerateContacts
import MaskInductionPiece
import PilotTransferIntervals

/-!
# Cost of exposing separated shifts

For probabilities in [p,1-p], removing e mask positions increases
any one-start probability by a factor at most p^(-e). The contact
count therefore upgrades the isolated-shift estimate to the
separated estimate with the exponent ω|W| from Section 7.
The last result gives the corresponding input to mask induction.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {θ : Params} {W S V : Finset ℤ} {P : Profile} {b : Bool}
  {K N : ℕ} {C q : ℝ}

def InBounds (θ : Params) (P : Profile) : Prop :=
  ∀ z, θ.p ≤ P z ∧ P z ≤ 1-θ.p

theorem InBounds.unit (hp : InBounds θ P) : ∀ z, 0 ≤ P z ∧ P z ≤ 1 :=
  fun z => ⟨θ.p_pos.le.trans (hp z).1, (hp z).2.trans (sub_le_self _ θ.p_pos.le)⟩

/-- The coefficient of the per-deletion loss in base two. -/
def logCost (θ : Params) : ℝ := -Real.logb 2 θ.p

theorem logCost_pos (θ : Params) : 0 < logCost θ := by
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    θ.p_pos (show θ.p < 1 by linarith only [θ.p_half])
  rw [Real.logb_one] at h
  exact neg_pos.mpr h

theorem omegaRate_pos (θ : Params) : 0 < omegaRate θ := div_pos (xi_pos θ) (by norm_num)

theorem thresholds (θ : Params) (hq : 0 < q) (hq' : q < 1) :
    ∃ K N : ℕ, 0 < K ∧ K ≤ N ∧ (1-θ.p)^K ≤ q ∧
      2*(K : ℝ)*logCost θ ≤ omegaRate θ*N := by
  obtain ⟨K, hk⟩ := exists_pow_lt_of_lt_one hq (sub_lt_self (1 : ℝ) θ.p_pos)
  have hkp : 0 < K := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hk
    exact hq'.not_ge hk.le
  obtain ⟨n, hn⟩ := exists_nat_gt (2*(K : ℝ)*logCost θ / omegaRate θ)
  refine ⟨K, max K n, hkp, le_max_left _ _, hk.le, ?_⟩
  rw [mul_comm (omegaRate θ)]
  exact (div_le_iff₀ (omegaRate_pos θ)).mp
    (hn.le.trans (Nat.cast_le.mpr (le_max_right _ _)))

private theorem contact_cost (hk : 0 < K) (hn : K ≤ N)
    (h : 2*(K : ℝ)*logCost θ ≤ omegaRate θ*N)
    (hs : N ≤ S.card) (he : S.card * (W \ V).card ≤ 2*K*W.card) :
    logCost θ * (W \ V).card ≤ omegaRate θ * W.card := by
  have hp : (0 : ℝ) < S.card := Nat.cast_pos.mpr ((hk.trans_le hn).trans_le hs)
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (omegaRate_pos θ).le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg W.card)
  have h₃ : (S.card : ℝ) * (W \ V).card ≤ 2*(K : ℝ)*W.card := by exact_mod_cast he
  have h₄ := mul_le_mul_of_nonneg_left h₃ (logCost_pos θ).le
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₂, h₄]

theorem mask_lower (hp : InBounds θ P) (b : Bool) (x : ℤ) (U : Finset ℤ) :
    θ.p^U.card ≤ maskProduct P U b x := by
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => θ.p_pos.le)
  intro t _
  cases b
  · exact le_sub_comm.mp (hp (x+t)).2
  · exact (hp (x+t)).1

theorem deletion_cost (hp : InBounds θ P) (hv : V ⊆ W)
    (hc : logCost θ * (W \ V).card ≤ omegaRate θ * W.card) (b : Bool) (x : ℤ) :
    maskProduct P V b x ≤ (2 : ℝ)^(omegaRate θ * W.card) * maskProduct P W b x := by
  have hl : (2 : ℝ)^(-(omegaRate θ*W.card)) ≤ maskProduct P (W \ V) b x := by
    apply le_trans _ (mask_lower hp _ _ _)
    have he : θ.p^(W \ V).card =
        (2 : ℝ)^(Real.logb 2 θ.p * (W \ V).card) := by
      rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) θ.p_pos]
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold logCost at hc
    linarith only [hc]
  have he : maskProduct P (W \ V) b x * maskProduct P V b x = maskProduct P W b x :=
    prod_sdiff hv
  rw [Real.rpow_neg (by norm_num)] at hl
  have hh := (mul_le_mul_of_nonneg_right hl (maskProduct_nonneg hp V b x)).trans_eq he
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ)^(omegaRate θ*W.card))).mp hh

/-- First and second conclusions of the separated translate lemma. -/
def IsolatedEstimate (θ : Params) (K : ℕ) (C : ℝ) : Prop :=
  ∀ (P : Profile), InBounds θ P → ∀ (b : Bool) (J : Window) (W S : Finset ℤ),
    Isolated S W J.n → K ≤ S.card →
    J.mean P W b ≤ C * ∑ x ∈ J.points, maskProduct P W b x

def SeparatedEstimate (θ : Params) (N : ℕ) (C : ℝ) : Prop :=
  ∀ (P : Profile), InBounds θ P → ∀ (b : Bool) (J : Window) (W S : Finset ℤ),
    S ⊆ W → Separated S J.n → N ≤ S.card →
    J.mean P W b ≤ C * (2 : ℝ)^(omegaRate θ * W.card) *
      ∑ x ∈ J.points, maskProduct P W b x

theorem separated_estimate (hk : 0 < K) (hn : K ≤ N) (hc : 0 ≤ C)
    (h : 2*(K : ℝ)*logCost θ ≤ omegaRate θ*N) (his : IsolatedEstimate θ K C) :
    SeparatedEstimate θ N C := by
  intro P hp b J W S hsw hsep hs
  obtain ⟨V, hv, R, hr, he, hcount⟩ := isolate_by_deleting hsw hsep (hn.trans hs)
  have hcost := contact_cost hk hn h hs hcount
  have hmean := maskMean_mono (N := J.n) (N' := J.n) hp.unit hv (le_refl J.l)
    (le_refl (J.l+J.n)) b
  apply (hmean.trans (his P hp b J V R hr he.ge)).trans
  have hsum := sum_le_sum (s := J.points) (fun x _ => deletion_cost hp hv hcost b x)
  rw [← mul_sum] at hsum
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum hc

theorem SeparatedEstimate.exposed (h : SeparatedEstimate θ N C)
    (hc : 0 ≤ C) {s : Scale} (hs : N ≤ s.K) (hC : C ≤ s.C)
    (D : Finset ℤ) (hp : InBounds θ P) (b : Bool) :
    Exposed θ s D P b := by
  rintro J W _ ⟨S, hsw, he, hsep⟩
  apply (h P hp b J W S hsw hsep (hs.trans_eq he.symm)).trans
  have hq := q_pos θ
  have hu := sum_le_sum (s := J.points) (fun x _ => maskProduct_le hp W b x)
  rw [sum_const, nsmul_eq_mul, J.card_points] at hu
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C *
    (2 : ℝ)^(omegaRate θ * W.card))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg J.n)) (by positivity))
  exact le_of_eq (by ring)

#print axioms thresholds
#print axioms deletion_cost
#print axioms separated_estimate
#print axioms SeparatedEstimate.exposed
end SumsetModerate
