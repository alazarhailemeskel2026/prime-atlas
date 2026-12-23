import PilotTransferProgression
import MaskInductionSavings

/-!
# Conditional probability of one rank of a progression mask

For every run in a shift mask, the sign probability factors into the
product on the run and the product on the remaining sites. The
deterministic progression estimate and the extra decay from these
remaining sites give the eighth power of the progression cost used in
the mask induction. At a clean site the pilot weight is absent.

The general mask estimate, with the eighth power of the decay factor,
uses only the bounds on the one-site probabilities.
-/

set_option autoImplicit false
open Finset Real MaskInduction
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {P : Profile} {θ : Params} {b : Bool} {T : Finset ℤ}
  {k s d : ℕ} {a x : ℤ}

/-- The probability at a fixed rank, conditional on P. -/
def maskProduct (P : Profile) (T : Finset ℤ) (b : Bool) (x : ℤ) : ℝ :=
  ∏ t ∈ T, colorProb b (P (x + t))

theorem maskProduct_nonneg (hp : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (T : Finset ℤ) (b : Bool) (x : ℤ) : 0 ≤ maskProduct P T b x :=
  prod_nonneg fun _ _ => (colorProb_bounds (hp _) b).1

theorem maskProduct_le (hp : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (T : Finset ℤ) (b : Bool) (x : ℤ) :
    maskProduct P T b x ≤ (1 - θ.p) ^ T.card := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => (colorProb_bounds (hp _) b).1)
    (fun _ _ => (colorProb_bounds (hp _) b).2)

theorem maskProduct_decay (hp : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (T : Finset ℤ) (b : Bool) (x : ℤ) :
    maskProduct P T b x ≤ decay (sigma θ) T.card ^ 8 := by
  apply (maskProduct_le hp T b x).trans
  rw [q_pow, decay, decay, ← rpow_mul_natCast (by norm_num)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  unfold sigma rho
  norm_num
  linarith only [mul_nonneg (xi_pos θ).le (Nat.cast_nonneg T.card)]

/-- Separate exactly the k sites on a positive-step run. -/
theorem maskProduct_run (hp : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (h : Run T k a d) (b : Bool) (x : ℤ) :
    maskProduct P T b x ≤ ap b d k (x + a) P * (1 - θ.p) ^ (T.card - k) := by
  let f := fun i : ℕ => a + (i : ℤ) * d
  have hi : Function.Injective f := by
    intro i j he
    have hd : (d : ℤ) ≠ 0 := by exact_mod_cast h.1.ne'
    exact_mod_cast mul_right_cancel₀ hd (add_left_cancel he)
  let D := (range k).image f
  have hd : D ⊆ T := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact h.2 i (mem_range.mp hi)
  have hc : D.card = k := (card_image_of_injective _ hi).trans (card_range k)
  have he : maskProduct P D b x = ap b d k (x + a) P := by
    unfold maskProduct D
    rw [prod_image hi.injOn]
    simp only [ap, f, Int.natCast_mul, add_assoc]
  have hf : maskProduct P T b x = ap b d k (x + a) P * maskProduct P (T \ D) b x := by
    rw [← he, mul_comm]
    exact (prod_sdiff hd).symm
  rw [hf]
  apply mul_le_mul_of_nonneg_left _ (ap_nonneg hp _ _ _ _)
  simpa only [card_sdiff_of_subset hd, hc] using maskProduct_le hp (T \ D) b x

private theorem run_decay (θ : Params) (hk : k ≤ s) :
    (2 : ℝ) ^ (-(8 * k : ℝ)) * (1 - θ.p) ^ (s - k) ≤ progCost θ k s ^ 8 := by
  rw [q_pow, progCost, ← rpow_mul_natCast (by norm_num), decay, ← rpow_add (by norm_num)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_sub hk]
  unfold rho
  norm_num
  linarith only [mul_nonneg (xi_pos θ).le
    (sub_nonneg.mpr (show (k : ℝ) ≤ s by exact_mod_cast hk))]

namespace DefectSystem

variable {S : DefectSystem} {j₀ : ℕ} {J : Finset ℕ} {B Q : ℝ}

private theorem mask_cost_aux (hA : 8 ≤ S.A)
    (hp : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1 - S.θ.p)
    (h : Run T k a d) (hk : 0 < k) (hb : (d : ℝ) ≤ B)
    (hsp : apSpan d k ≤ 2 * S.R + 1) (hJ : j₀ ≤ S.index k → S.index k ∈ J)
    (hq : 1 ≤ Q) (hcharge : ∀ i ∈ J, d ≤ 2 ^ i →
      S.elementary i (translate (x + a) P) → (2 : ℝ) ^ (1000 * i) ≤ Q) :
    maskProduct P T S.b x ≤ S.coefficient j₀ * progCost S.θ k T.card ^ 8 *
      B ^ (8 * S.ε) * Q ^ (0.1 : ℝ) := by
  let M := S.coefficient j₀ * B ^ (8 * S.ε) * Q ^ (0.1 : ℝ)
  have hB := (show (0 : ℝ) < d by exact_mod_cast h.1).trans_le hb
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (zero_le_one.trans (S.coefficient_ge_one j₀))
    (rpow_nonneg hB.le _)) (rpow_nonneg (zero_le_one.trans hq) _)
  calc
    _ ≤ ap S.b d k (x + a) P * (1 - S.θ.p) ^ (T.card - k) := maskProduct_run hp h S.b x
    _ ≤ (M * (2 : ℝ) ^ (-(8 * k : ℝ))) * (1 - S.θ.p) ^ (T.card - k) :=
      mul_le_mul_of_nonneg_right (progression_bound hA h.1 hk hb hsp hJ hp hq hcharge)
        (pow_nonneg (q_pos _).le _)
    _ = M * ((2 : ℝ) ^ (-(8 * k : ℝ)) * (1 - S.θ.p) ^ (T.card - k)) := mul_assoc _ _ _
    _ ≤ M * progCost S.θ k T.card ^ 8 := mul_le_mul_of_nonneg_left (run_decay S.θ h.card) hM
    _ = _ := by unfold M; ring

/-- The conditional mask cost estimate. The required dyadic index,
if above the lower cutoff, must be in the chosen band. -/
theorem mask_cost (hA : 8 ≤ S.A)
    (hp : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1 - S.θ.p)
    (h : Run T k a d) (hk : 0 < k) (hb : (d : ℝ) ≤ B)
    (hsp : apSpan d k ≤ 2 * S.R + 1) (hJ : j₀ ≤ S.index k → S.index k ∈ J) (x : ℤ) :
    maskProduct P T S.b x ≤ S.coefficient j₀ * progCost S.θ k T.card ^ 8 *
      B ^ (8 * S.ε) * S.weight J (translate (x + a) P) ^ (0.1 : ℝ) :=
  mask_cost_aux hA hp h hk hb hsp hJ (S.one_le_weight J _)
    (fun _ hi _ hf => weight_of_enlarged hi (elementary_enlarged hf))

/-- At a clean reference site the same estimate holds without F. -/
theorem mask_cost_clean (hA : 8 ≤ S.A)
    (hp : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1 - S.θ.p)
    (h : Run T k a d) (hk : 0 < k) (hb : (d : ℝ) ≤ B)
    (hsp : apSpan d k ≤ 2 * S.R + 1) (hJ : j₀ ≤ S.index k → S.index k ∈ J)
    (hclean : S.Clean J d (translate (x + a) P)) :
    maskProduct P T S.b x ≤
      S.coefficient j₀ * progCost S.θ k T.card ^ 8 * B ^ (8 * S.ε) := by
  simpa only [Real.one_rpow, mul_one] using
    mask_cost_aux (x := x) hA hp h hk hb hsp hJ (Q := 1) le_rfl
      (fun i hi hd hf => False.elim (hclean i hi hd hf))

end DefectSystem

#print axioms maskProduct_decay
#print axioms maskProduct_run
#print axioms DefectSystem.mask_cost
#print axioms DefectSystem.mask_cost_clean

end PilotTransfer
