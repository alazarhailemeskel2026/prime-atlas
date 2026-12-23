import PilotTransferMasks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Bounded differences for independent finite signs

A direct exponential-moment proof suffices for the simultaneous mask
tests. We use an independent copy of a single Bernoulli draw to bound
the centered moment by a hyperbolic cosine. The resulting exponent
is -t²/(2V), where V bounds the sum of the squares of the one-site
changes. The proof works for arbitrary, possibly unequal probabilities.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {P : Profile} {D : Finset ℤ} {f g : Signs → ℝ} {c : ℤ → ℝ}
  {x : ℤ} {M V t : ℝ}

def siteProb (P : Profile) (D : Finset ℤ) (E : Signs → Prop) : ℝ :=
  siteMean P D fun w => if E w then 1 else 0

theorem siteProb_mono (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) {E F : Signs → Prop}
    (h : ∀ w, E w → F w) : siteProb P D E ≤ siteProb P D F := by
  apply siteMean_mono hP
  intro w
  by_cases he : E w
  · simp [he, h w he]
  · simp only [if_neg he]
    split <;> norm_num

/-- Any finite family of tests can use one common sign experiment. -/
theorem siteProb_union {α : Type} (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (D : Finset ℤ) (S : Finset α) (E : α → Signs → Prop) :
    siteProb P D (fun w => ∃ i ∈ S, E i w) ≤ ∑ i ∈ S, siteProb P D (E i) := by
  let F : α → Signs → ℝ := fun i w => if E i w then 1 else 0
  change _ ≤ ∑ i ∈ S, siteMean P D (F i)
  rw [← siteMean_sum]
  apply siteMean_mono hP
  intro w
  have hf : ∀ i ∈ S, 0 ≤ F i w := by
    intro i _
    unfold F
    split <;> norm_num
  by_cases he : ∃ i ∈ S, E i w
  · simp only [if_pos he]
    obtain ⟨i, hi, hw⟩ := he
    simpa only [F, if_pos hw] using single_le_sum hf hi
  · simp only [if_neg he]
    exact sum_nonneg hf

theorem siteMean_add (P : Profile) (D : Finset ℤ) (f g : Signs → ℝ) :
    siteMean P D (fun w => f w + g w) = siteMean P D f + siteMean P D g := by
  simp only [siteMean, mul_add, sum_add_distrib]

theorem siteMean_dist (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (D : Finset ℤ)
    (h : ∀ w, |f w - g w| ≤ M) : |siteMean P D f - siteMean P D g| ≤ M := by
  have aux : ∀ f g : Signs → ℝ, (∀ w, f w - g w ≤ M) →
      siteMean P D f - siteMean P D g ≤ M := by
    intro a b hab
    apply sub_le_iff_le_add.mpr
    have he := siteMean_mono (f := a) (g := fun w => M + b w) hP D
      (fun w => sub_le_iff_le_add.mp (hab w))
    rwa [siteMean_add, siteMean_const] at he
  exact abs_sub_le_iff.mpr ⟨aux _ _ (fun w => (abs_sub_le_iff.mp (h w)).1),
    aux _ _ (fun w => (abs_sub_le_iff.mp (h w)).2)⟩

/-- Prescribe a single coordinate. -/
def putSign (x : ℤ) (b : Bool) (w : Signs) : Signs :=
  fun z => if z = x then b else w z

/-- Split a finite product expectation into its two Bernoulli branches. -/
theorem siteMean_insert (P : Profile) (hx : x ∉ D) (f : Signs → ℝ) :
    siteMean P (insert x D) f =
      (1 - P x) * siteMean P D (fun w => f (putSign x false w)) +
      P x * siteMean P D (fun w => f (putSign x true w)) := by
  unfold siteMean
  rw [sum_powerset_insert hx, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  have hn : x ∉ U := fun hm => hx (mem_powerset.mp hU hm)
  have h₀ : putSign x false (signs U) = signs U := by
    funext z
    by_cases hz : z = x <;> simp [putSign, hz, signs, hn]
  have h₁ : putSign x true (signs U) = signs (insert x U) := by
    funext z
    by_cases hz : z = x <;> simp [putSign, hz, signs]
  have he : siteMass P D (insert x U) = siteMass P D U := by
    apply prod_congr rfl
    intro z hz
    have hne : z ≠ x := fun h => hx (h ▸ hz)
    simp [signs, hne]
  have hp : siteMass P (insert x D) (insert x U) = P x * siteMass P D U := by
    rw [← he]
    simp [siteMass, prod_insert hx, signs, colorProb]
  have hm : siteMass P (insert x D) U = (1 - P x) * siteMass P D U := by
    simp [siteMass, prod_insert hx, signs, colorProb, hn]
  simp only [h₀, h₁, hp, hm]
  ring

/-- The product with the opposite exponential moment bounds the
centered moment. This uses only the tangent line at zero. -/
private theorem center_exp {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (a b : ℝ) :
    1 ≤ exp ((1 - p) * a + p * b) * ((1 - p) * exp (-a) + p * exp (-b)) := by
  let m := (1 - p) * a + p * b
  calc
    1 = (1 - p) * ((m - a) + 1) + p * ((m - b) + 1) := by dsimp [m]; ring
    _ ≤ (1 - p) * exp (m - a) + p * exp (m - b) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_one_le_exp _) (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp)
    _ = _ := by simp only [sub_eq_add_neg, exp_add, m]; ring

private theorem symm_exp {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (a b : ℝ) :
    ((1 - p) * exp a + p * exp b) * ((1 - p) * exp (-a) + p * exp (-b))
      ≤ exp ((a - b) ^ 2 / 2) := by
  let q := 1 - p
  have hq' : 0 ≤ q := sub_nonneg.mpr hq
  have he : 1 ≤ exp ((a - b) ^ 2 / 2) := by
    rw [← Real.exp_zero, exp_le_exp]
    positivity
  calc
    _ = (q ^ 2 * (exp a * exp (-a)) + p ^ 2 * (exp b * exp (-b))) +
        q * p * (exp a * exp (-b) + exp b * exp (-a)) := by dsimp [q]; ring
    _ = (q ^ 2 + p ^ 2) + 2 * q * p * cosh (a - b) := by
      rw [cosh_eq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, add_neg_cancel,
        add_neg_cancel, Real.exp_zero, neg_sub, sub_eq_add_neg, sub_eq_add_neg]
      ring
    _ ≤ (q ^ 2 + p ^ 2) * exp ((a - b) ^ 2 / 2) +
        2 * q * p * exp ((a - b) ^ 2 / 2) :=
      add_le_add (le_mul_of_one_le_right (by positivity) he)
        (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (by positivity))
    _ = _ := by dsimp [q]; ring

private theorem bernoulli_exp {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (a b : ℝ) :
    (1 - p) * exp a + p * exp b ≤ exp ((1 - p) * a + p * b + (a - b) ^ 2 / 2) := by
  have hq' : 0 ≤ 1 - p := sub_nonneg.mpr hq
  calc
    _ ≤ ((1 - p) * exp a + p * exp b) *
        (exp ((1 - p) * a + p * b) * ((1 - p) * exp (-a) + p * exp (-b))) :=
      le_mul_of_one_le_right (by positivity) (center_exp hp hq a b)
    _ = exp ((1 - p) * a + p * b) *
        (((1 - p) * exp a + p * exp b) * ((1 - p) * exp (-a) + p * exp (-b))) :=
      mul_left_comm _ _ _
    _ ≤ exp ((1 - p) * a + p * b) * exp ((a - b) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (symm_exp hp hq a b) (exp_pos _).le
    _ = _ := (exp_add _ _).symm

/-- Single-site changes, with a distinct possible bound for each site. -/
def SiteBounds (D : Finset ℤ) (c : ℤ → ℝ) (f : Signs → ℝ) : Prop :=
  ∀ x ∈ D, ∀ w v : Signs, (∀ z, z ≠ x → w z = v z) → |f w - f v| ≤ c x

theorem SiteBounds.exp_moment (h : SiteBounds D c f) (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (s : ℝ) :
    siteMean P D (fun w => exp (s * f w)) ≤
      exp (s * siteMean P D f + (s ^ 2 / 2) * ∑ x ∈ D, (c x) ^ 2) := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [siteMean, siteMass]
  | @insert x D hx ih =>
    let F := fun b w => f (putSign x b w)
    have hf (b : Bool) : SiteBounds D c (F b) := by
      intro z hz w v he
      apply h z (mem_insert_of_mem hz)
      intro i hi
      simp only [putSign, he i hi]
    have hd : |siteMean P D (F false) - siteMean P D (F true)| ≤ c x := by
      apply siteMean_dist hP
      intro w
      apply h x (mem_insert_self _ _)
      intro z hz
      simp [putSign, hz]
    have hsq := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hd.trans (le_abs_self _)))
      (sq_nonneg s)
    let m := fun b => siteMean P D (F b)
    let V := (s ^ 2 / 2) * ∑ z ∈ D, (c z) ^ 2
    let a := s * m false + V
    let b := s * m true + V
    obtain ⟨hp, hq⟩ := hP x
    rw [siteMean_insert P hx, siteMean_insert P hx, sum_insert hx]
    calc
      _ ≤ (1 - P x) * exp a + P x * exp b :=
        add_le_add (mul_le_mul_of_nonneg_left (ih (hf false)) (sub_nonneg.mpr hq))
          (mul_le_mul_of_nonneg_left (ih (hf true)) hp)
      _ ≤ exp ((1 - P x) * a + P x * b + (a - b) ^ 2 / 2) := bernoulli_exp hp hq _ _
      _ ≤ _ := by
        apply exp_le_exp.mpr
        change _ ≤ s * ((1 - P x) * m false + P x * m true) +
          s ^ 2 / 2 * ((c x) ^ 2 + ∑ z ∈ D, (c z) ^ 2)
        change s ^ 2 * (m false - m true) ^ 2 ≤ s ^ 2 * (c x) ^ 2 at hsq
        dsimp only [a, b, V]
        linarith only [hsq]

/-- An arbitrary upper bound M on the mean and an arbitrary positive
upper bound V on the sum of squared differences suffice. -/
theorem SiteBounds.tail (h : SiteBounds D c f) (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (hm : siteMean P D f ≤ M) (hv : ∑ x ∈ D, (c x) ^ 2 ≤ V)
    (hv' : 0 < V) (ht : 0 < t) :
    siteProb P D (fun w => M + t < f w) ≤ exp (-(t ^ 2) / (2 * V)) := by
  let s := t / V
  have hs : 0 < s := div_pos ht hv'
  have hmark : ∀ w, (if M + t < f w then (1 : ℝ) else 0) ≤
      exp (-(s * (M + t))) * exp (s * f w) := by
    intro w
    rw [← exp_add]
    split
    · rename_i he
      rw [← Real.exp_zero, exp_le_exp]
      rw [neg_add_eq_sub]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left he.le hs.le)
    · exact (exp_pos _).le
  calc
    _ ≤ siteMean P D (fun w => exp (-(s * (M + t))) * exp (s * f w)) :=
      siteMean_mono hP D hmark
    _ = exp (-(s * (M + t))) * siteMean P D (fun w => exp (s * f w)) :=
      siteMean_const_mul _ _ _ _
    _ ≤ exp (-(s * (M + t))) *
        exp (s * siteMean P D f + (s ^ 2 / 2) * ∑ x ∈ D, (c x) ^ 2) :=
      mul_le_mul_of_nonneg_left (h.exp_moment hP s) (exp_pos _).le
    _ ≤ exp (-(s * (M + t))) * exp (s * M + (s ^ 2 / 2) * V) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add
        (mul_le_mul_of_nonneg_left hm hs.le)
        (mul_le_mul_of_nonneg_left hv (by positivity)))) (exp_pos _).le
    _ = _ := by
      rw [← exp_add]
      congr 1
      dsimp only [s]
      field_simp
      ring

#print axioms siteProb_union
#print axioms SiteBounds.exp_moment
#print axioms SiteBounds.tail

end PilotTransfer
