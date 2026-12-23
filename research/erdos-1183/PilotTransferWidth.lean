import PilotTransferProducts
import Mathlib.Data.Real.Sqrt

/-!
# Width and the expected masked maximum

A fiber of the weighted rank is an antichain. We sum the resulting
width bound over exactly the available ranks, then apply finite
Cauchy–Schwarz at each rank. No independence between the selected
lattice and the signs is required. The final estimates accept a
second moment bound on the largest width as a separate input.
-/

set_option autoImplicit false
open Finset Real MaskInduction
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {P : Profile} {T D : Finset ℤ} {l : ℤ} {N m : ℕ} {b : Bool}
  {w : Signs} {C : Candidate} {M Q : ℝ}

/-- Maximum width of any admissible candidate, with zero for the
empty choice. Its optimizer need not maximize size. -/
def maskWidth (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (w : Signs) : ℕ :=
  ((range (2 ^ (N - 1) + 1)).filter fun k =>
    ∃ C : Candidate, C.Admissible l N (masked T b w) ∧ C.width = k).sup id

theorem Candidate.Admissible.le_maskWidth (h : C.Admissible l N (masked T b w)) :
    C.width ≤ maskWidth T l N b w := by
  unfold maskWidth
  exact Finset.le_sup (f := id) (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (C.width_le_size.trans h.size_le)), C, h, rfl⟩)

theorem maskWidth_le_iff : maskWidth T l N b w ≤ m ↔
    ∀ C : Candidate, C.Admissible l N (masked T b w) → C.width ≤ m := by
  refine ⟨fun h _ hc => hc.le_maskWidth.trans h, ?_⟩
  intro h
  apply Finset.sup_le
  intro k hk
  obtain ⟨C, hc, he⟩ := (mem_filter.mp hk).2
  exact he ▸ h C hc

theorem maskWidth_le_maskMax (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (w : Signs) :
    maskWidth T l N b w ≤ maskMax T l N b w :=
  maskWidth_le_iff.mpr fun C hc => C.width_le_size.trans hc.le_idealMax

theorem maskWidth_depends (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) :
    DependsOn (maskSites T l N) (fun w => (maskWidth T l N b w : ℝ)) := by
  have mono : ∀ w v : Signs, (∀ z ∈ maskSites T l N, w z = v z) →
      maskWidth T l N b w ≤ maskWidth T l N b v := by
    intro w v he
    apply maskWidth_le_iff.mpr
    intro C hc
    apply Candidate.Admissible.le_maskWidth
    intro I hi
    obtain ⟨hl, hu, hm⟩ := hc I hi
    exact ⟨hl, hu, fun t ht =>
      (he _ (mem_maskSites (mem_sites.mpr ⟨hl, hu⟩) ht)).symm.trans (hm t ht)⟩
  intro w v he
  exact congrArg Nat.cast (le_antisymm (mono w v he) (mono v w fun z hz => (he z hz).symm))

theorem maskMax_le_width_hits (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (w : Signs) :
    maskMax T l N b w ≤
      maskWidth T l N b w * ((sites l N).filter (masked T b w)).card := by
  apply idealMax_le_iff.mpr
  intro C hc
  have hm : ∀ I ∈ WeightedPoset.ideals C.carrier,
      C.rank I ∈ (sites l N).filter (masked T b w) := by
    intro I hi
    obtain ⟨hl, hu, ht⟩ := hc I hi
    exact mem_filter.mpr ⟨mem_sites.mpr ⟨hl, hu⟩, ht⟩
  apply card_le_mul_card_image_of_maps_to hm
  intro z _
  exact (WeightedDeletion.rank_multiplicity _ C.weight C.positive C.shift z).trans
    hc.le_maskWidth

theorem maskMax_le_width_length (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (w : Signs) :
    maskMax T l N b w ≤ maskWidth T l N b w * N :=
  (maskMax_le_width_hits _ _ _ _ _).trans
    (Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (sites_card _ _).le))

/-- Finite Cauchy–Schwarz with the product masses. -/
theorem siteMean_cauchy (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (D : Finset ℤ)
    (f g : Signs → ℝ) :
    siteMean P D (fun w => f w * g w) ≤
      √(siteMean P D (fun w => f w ^ 2)) * √(siteMean P D (fun w => g w ^ 2)) := by
  let a := fun U => √(siteMass P D U)
  have ha : ∀ U, (a U) ^ 2 = siteMass P D U := fun U => sq_sqrt (siteMass_nonneg hP D U)
  have he (U : Finset ℤ) : a U * f (signs U) * (a U * g (signs U)) =
      siteMass P D U * (f (signs U) * g (signs U)) := by
    rw [← ha U]
    ring
  simpa only [siteMean, he, mul_pow, ha] using
    Real.sum_mul_le_sqrt_mul_sqrt D.powerset
      (fun U => a U * f (signs U)) (fun U => a U * g (signs U))

theorem siteMean_event (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (D : Finset ℤ)
    (f : Signs → ℝ) (E : Signs → Prop) :
    siteMean P D (fun w => f w * if E w then 1 else 0) ≤
      √(siteMean P D (fun w => f w ^ 2)) * √(siteProb P D E) := by
  have he (w : Signs) : (if E w then (1 : ℝ) else 0) ^ 2 = (if E w then 1 else 0) := by
    split <;> norm_num
  simpa only [siteProb, he] using siteMean_cauchy hP D f (fun w => if E w then 1 else 0)

/-- The width second moment under the signs of this mask. -/
def widthSecond (P : Profile) (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) : ℝ :=
  siteMean P (maskSites T l N) (fun w => (maskWidth T l N b w : ℝ) ^ 2)

theorem widthSecond_enlarge (P : Profile) (b : Bool) (hd : maskSites T l N ⊆ D) :
    siteMean P D (fun w => (maskWidth T l N b w : ℝ) ^ 2) = widthSecond P T l N b := by
  have h : DependsOn (maskSites T l N) (fun w => (maskWidth T l N b w : ℝ) ^ 2) :=
    fun w v he => congrArg (fun x : ℝ => x ^ 2) (maskWidth_depends T l N b w v he)
  exact h.enlarge P hd

theorem maskMean_le_width (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) :
    maskMean P T l N b ≤ ∑ z ∈ sites l N,
      √(widthSecond P T l N b) * √(maskProduct P T b z) := by
  let f := fun (z : ℤ) (w : Signs) =>
    (maskWidth T l N b w : ℝ) * if masked T b w z then 1 else 0
  have hm (w : Signs) : (maskMax T l N b w : ℝ) ≤ ∑ z ∈ sites l N, f z w := by
    unfold f
    rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast maskMax_le_width_hits T l N b w
  unfold maskMean
  apply le_trans (siteMean_mono hP (maskSites T l N) hm)
  rw [siteMean_sum]
  apply sum_le_sum
  intro z hz
  have he : siteProb P (maskSites T l N) (fun w => masked T b w z) =
      maskProduct P T b z := masked_probability P T b hz
  rw [← he]
  exact siteMean_event hP _ _ _

/-- The contribution of an exceptional event chosen on a larger domain.
No independence between that event and the underlying mask is used. -/
theorem maskMax_on_event (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (hd : maskSites T l N ⊆ D) (b : Bool) (E : Signs → Prop) :
    siteMean P D (fun w => (maskMax T l N b w : ℝ) * if E w then 1 else 0) ≤
      N * (√(widthSecond P T l N b) * √(siteProb P D E)) := by
  let f := fun w => (maskWidth T l N b w : ℝ)
  have hm (w : Signs) : (maskMax T l N b w : ℝ) * (if E w then (1 : ℝ) else 0) ≤
      N * (f w * (if E w then 1 else 0)) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right
    · rw [mul_comm]
      unfold f
      exact_mod_cast maskMax_le_width_length T l N b w
    · split <;> norm_num
  apply le_trans (siteMean_mono hP D hm)
  rw [siteMean_const_mul, ← widthSecond_enlarge P b hd]
  exact mul_le_mul_of_nonneg_left (siteMean_event hP D f E) (Nat.cast_nonneg _)

theorem maskMean_of_second (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (hm : widthSecond P T l N b ≤ M)
    (hq : ∀ z ∈ sites l N, maskProduct P T b z ≤ Q) :
    maskMean P T l N b ≤ N * (√M * √Q) := by
  apply (maskMean_le_width hP T l N b).trans
  calc
    _ ≤ ∑ _z ∈ sites l N, √M * √Q := by
      apply sum_le_sum
      intro z hz
      exact mul_le_mul (sqrt_le_sqrt hm) (sqrt_le_sqrt (hq z hz))
        (sqrt_nonneg _) (sqrt_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, sites_card]

theorem maskMean_decay_of_second {θ : Params}
    (hp : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (hm : widthSecond P T l N b ≤ M) :
    maskMean P T l N b ≤ N * (√M * decay (sigma θ) T.card ^ 4) := by
  have hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1 := fun z =>
    ⟨θ.p_pos.le.trans (hp z).1, (hp z).2.trans (sub_le_self _ θ.p_pos.le)⟩
  have he : √(decay (sigma θ) T.card ^ 8) = decay (sigma θ) T.card ^ 4 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, sqrt_sq (pow_nonneg (decay_pos _ _).le _)]
  rw [← he]
  exact maskMean_of_second hP hm (fun z _ => maskProduct_decay hp T b z)

#print axioms maskWidth_le_iff
#print axioms maskMax_le_width_hits
#print axioms siteMean_cauchy
#print axioms maskMean_le_width
#print axioms maskMax_on_event
#print axioms maskMean_decay_of_second

end PilotTransfer
