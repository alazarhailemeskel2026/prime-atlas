import PilotTransferCapped
import PilotTransferDifferences

/-!
# Deviation of the capped maximum for one fixed shift mask

Only the sites used by this mask enter the sum of squared differences,
even if other masks are being tested in the same sign experiment.
The cubic deletion bound supplies enough slack for the elementary
bounded-differences estimate to give the required exponent 0.057.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {P : Profile} {W D : Finset ℤ} {l : ℤ} {N : ℕ} {B C t V : ℝ}

/-- A finite conditional tail estimate for an arbitrary nonnegative cap C. -/
theorem cappedMax_tail (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (hd : maskSites W l N ⊆ D) (b : Bool) (hc : 0 ≤ C) (ht : 0 < t)
    (hv : N * (W.card : ℝ) * (W.card * (2 * C ^ 3)) ^ 2 ≤ V) (hp : 0 < V) :
    siteProb P D (fun w => maskMean P W l N b + t < cappedMax W l N b hc w) ≤
      exp (-(t ^ 2) / (2 * V)) := by
  let S := maskSites W l N
  let Z := cappedMax W l N b hc
  let c := fun _ : ℤ => (W.card : ℝ) * (2 * C ^ 3)
  have hz : SiteBounds S c Z := fun _ _ _ _ he => cappedMax_one_site W l N b hc he
  have he : DependsOn S (fun w => if maskMean P W l N b + t < Z w then (1 : ℝ) else 0) := by
    intro w v h
    have h' : Z w = Z v := cappedMax_depends W l N b hc _ _ h
    simp only [h']
  have hvar : ∑ x ∈ S, (c x) ^ 2 ≤ V := by
    simp only [c, sum_const, nsmul_eq_mul]
    apply le_trans _ hv
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [mul_comm]
    exact_mod_cast maskSites_card W l N
  unfold siteProb
  rw [he.enlarge P hd]
  exact hz.tail hP (cappedMean_le_maskMean hP b hc (Subset.refl S)) hvar hp ht

/-- Sum of integer shift sets, counting a shift only once. -/
def maskSum (T U : Finset ℤ) : Finset ℤ :=
  T.biUnion fun t => U.image fun u => t + u

theorem mem_maskSum {T U : Finset ℤ} {z : ℤ} :
    z ∈ maskSum T U ↔ ∃ t ∈ T, ∃ u ∈ U, t + u = z := by
  simp only [maskSum, mem_biUnion, mem_image]

theorem maskSum_card (T U : Finset ℤ) : (maskSum T U).card ≤ T.card * U.card :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le

theorem maskSum_small {T U : Finset ℤ} (hb : 1 ≤ B)
    (ht : (T.card : ℝ) ≤ B ^ (0.0005 : ℝ)) (hu : (U.card : ℝ) ≤ B ^ (0.0005 : ℝ)) :
    ((maskSum T U).card : ℝ) ≤ B ^ (0.001 : ℝ) := by
  have hp : 0 < B := zero_lt_one.trans_le hb
  calc
    _ ≤ (T.card : ℝ) * U.card := by exact_mod_cast maskSum_card T U
    _ ≤ B ^ (0.0005 : ℝ) * B ^ (0.0005 : ℝ) := mul_le_mul ht hu (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← rpow_add hp]; norm_num

theorem testCap_nonneg (hb : 1 ≤ B) : 0 ≤ B ^ (0.001 : ℝ) :=
  rpow_nonneg (zero_le_one.trans hb) _

/-- Failure in the one-sided test at scale B. The center is the
unrestricted conditional mean for this particular mask and interval. -/
def deviation (P : Profile) (W : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool)
    (hb : 1 ≤ B) (w : Signs) : Prop :=
  maskMean P W l N b + N * B ^ (-0.01 : ℝ) <
    cappedMax W l N b (testCap_nonneg hb) w

private theorem exponent_bound (hb : 1 ≤ B) (hn : B ^ (0.09 : ℝ) ≤ N) :
    B ^ (0.057 : ℝ) / 8 ≤
      ((N : ℝ) * B ^ (-0.01 : ℝ)) ^ 2 / (2 * (4 * N * (B ^ (0.001 : ℝ)) ^ 9)) := by
  have hp := zero_lt_one.trans_le hb
  have hn' := (rpow_pos_of_pos hp _).trans_le hn
  have he : B ^ (0.057 : ℝ) * (B ^ (0.001 : ℝ)) ^ 9 ≤
      (N : ℝ) * (B ^ (-0.01 : ℝ)) ^ 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    rw [← rpow_mul_natCast hp.le, ← rpow_mul_natCast hp.le, ← rpow_add hp, ← rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hb
    norm_num
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  convert mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 8 * N by positivity) using 1 <;> ring

/-- Uniform bound per fixed mask at the scale, with no hypothesis
on P beyond validity of its Bernoulli probabilities. -/
theorem deviation_tail (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (hd : maskSites W l N ⊆ D) (b : Bool) (hb : 1 ≤ B)
    (hm : (W.card : ℝ) ≤ B ^ (0.001 : ℝ)) (hn : B ^ (0.09 : ℝ) ≤ N) :
    siteProb P D (deviation P W l N b hb) ≤ exp (-(B ^ (0.057 : ℝ)) / 8) := by
  have hp := zero_lt_one.trans_le hb
  have hn' := (rpow_pos_of_pos hp _).trans_le hn
  let q := B ^ (0.001 : ℝ)
  have hq : 0 < q := rpow_pos_of_pos hp _
  have hv : (N : ℝ) * W.card * (W.card * (2 * q ^ 3)) ^ 2 ≤ 4 * N * q ^ 9 := by
    calc
      _ ≤ (N : ℝ) * q * (q * (2 * q ^ 3)) ^ 2 := by
        have hle : (W.card : ℝ) ≤ q := hm
        gcongr
      _ = _ := by ring
  refine le_trans (cappedMax_tail (t := N * B ^ (-0.01 : ℝ)) hP hd b
    (testCap_nonneg hb) (by positivity) hv (by positivity)) ?_
  rw [exp_le_exp, neg_div, neg_div]
  exact neg_le_neg (exponent_bound hb hn)

#print axioms cappedMax_tail
#print axioms maskSum_small
#print axioms deviation_tail

end PilotTransfer
