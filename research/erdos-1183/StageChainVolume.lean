import StageChainIncidence
import StageChainPowers

/-!
# A uniform bound for enlargement volumes

The hypothesis at time n is exp(C m^0.3) individual rows on each
four-site set at each m. Summing over scales up to n² gives an exponent
no larger than C n^0.6, apart from a polynomial. A rate exp(-n^0.8)
therefore pays for both kinds of next record at all possible enlargements.
-/

set_option autoImplicit false
open Finset Filter Real
open LocalDeletion.Marker.Scale (dominate)
open scoped Classical Topology
noncomputable section
namespace StageChain
namespace Powers

def atFour (C : ℝ) (s : ℕ) := exp (C * (s:ℝ)^(0.3:ℝ))
def countFour (C : ℝ) (n : ℕ) := (n^2+1) * ⌊atFour C (n^2)⌋₊

variable {V I : Type} [DecidableEq V]

theorem four_total {n : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (S : I → Finset V) (L : Finset I) (m : I → ℕ) (hm : ∀ i ∈ L, m i ≤ n^2)
    (h : ∀ Q : Finset V, Q.card = 4 → ∀ s : ℕ,
      ((L.filter (fun i => m i = s ∧ Q ⊆ S i)).card : ℝ) ≤ atFour C s) :
    Four S L (countFour C n) := by
  let F := range (n^2+1)
  have hF : ∀ i ∈ L, m i ∈ F := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hm i hi))
  have hcard : n^2+1 = F.card := by simp [F]
  unfold countFour
  rw [hcard]
  apply four_scales S L m F _ hF
  intro Q hQ s hs
  have hle : s ≤ n^2 := Nat.le_of_lt_succ (mem_range.mp hs)
  refine Nat.le_floor ((h Q hQ s).trans ?_)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by norm_num)) hc)

theorem volume_bound {n : ℕ} {C : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ C) :
    (volume (cutoff n) (n^2) (countFour C n) : ℝ) ≤
      3 * (n:ℝ)^12 * exp (C * (n:ℝ)^(0.6:ℝ)) := by
  let Y := exp (C * (n:ℝ)^(0.6:ℝ))
  have he : 1 ≤ Y := one_le_exp_iff.mpr (mul_nonneg hc (rpow_nonneg (Nat.cast_nonneg _) _))
  have hh : atFour C (n^2) = Y := by
    unfold atFour Y
    rw [Nat.cast_pow,← rpow_natCast_mul (Nat.cast_nonneg _)]
    norm_num
  have hy : (⌊atFour C (n^2)⌋₊:ℝ) ≤ Y := (Nat.floor_le (exp_pos _).le).trans_eq hh
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : (cutoff n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast cutoff_le hn
  have h₁ : (cutoff n:ℝ) ≤ (n:ℝ)^12 * Y := by
    exact ht.trans ((pow_le_pow_right₀ hn' (by decide : 2 ≤ 12)).trans
      (le_mul_of_one_le_right (by positivity) he))
  have h₂ : (n:ℝ)^2 + 1 ≤ 2*(n:ℝ)^2 := by linarith [one_le_pow₀ hn' (n := 2)]
  have hd : (countFour C n:ℝ) ≤ 2 * (n:ℝ)^2 * Y := by
    unfold countFour
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    exact mul_le_mul h₂ hy (Nat.cast_nonneg _) (by positivity)
  unfold volume
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have hstep := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 4) hd
    (Nat.cast_nonneg _) (by positivity)
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_right hstep (sq_nonneg (n:ℝ)))).trans_eq ?_
  unfold Y
  ring

theorem absorb {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      (volume (cutoff n) (n^2) (countFour C n) : ℝ) * (rebate n + rebate n) ≤ 1 := by
  have h : Tendsto (fun x : ℝ => x^12 * exp (-(1/2) * x^(0.8:ℝ))) atTop (𝓝 0) := by
    have h' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (12/(0.8:ℝ))
      (1/2) (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.8))
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply, ← rpow_mul hx.le]
    norm_num
  have hg := dominate (show (0.6:ℝ)<0.8 by norm_num) C (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hg,
    tendsto_natCast_atTop_atTop.eventually (h.eventually (ge_mem_nhds
      (show (0:ℝ) < 1/6 by norm_num)))] with n hn hg h
  have he : exp (C * (n:ℝ) ^ (0.6:ℝ)) * rebate n ≤
      exp (-(1/2) * (n:ℝ) ^ (0.8:ℝ)) := by
    rw [rebate,← exp_add,exp_le_exp]
    linarith
  have hr : 0 ≤ rebate n := (exp_pos _).le
  calc
    _ ≤ (3 * (n:ℝ)^12 * exp (C * (n:ℝ)^(0.6:ℝ))) * (rebate n + rebate n) :=
      mul_le_mul_of_nonneg_right (volume_bound hn hc) (add_nonneg hr hr)
    _ = 6 * (n:ℝ)^12 * (exp (C * (n:ℝ)^(0.6:ℝ)) * rebate n) := by ring
    _ ≤ 6 * (n:ℝ)^12 * exp (-(1/2) * (n:ℝ)^(0.8:ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ 1 := by linarith

#print axioms four_total
#print axioms volume_bound
#print axioms absorb

end Powers
end StageChain
