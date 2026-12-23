import PilotTransferProducts

/-!
# Recovering a finite random set from its inclusion probabilities

The equality of the probabilities that all sites of each U are
retained determines the law on every subset. The proof subtracts
the terms for strict supersets by induction. The finite weighted
form also allows two successively sampled sign words. It is used
to justify the exposure of isolated translates in Section 7.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section
namespace SumsetModerate

/-- A weighted sample with output contained in A. -/
structure Sample (A : Finset ℤ) where
  ι : Type
  space : Finset ι
  wt : ι → ℝ
  out : ι → Finset ℤ
  sub : ∀ i, out i ⊆ A

namespace Sample
variable {A : Finset ℤ} (F G : Sample A)

def value (f : Finset ℤ → ℝ) : ℝ := ∑ i ∈ F.space, F.wt i * f (F.out i)

def mass (U : Finset ℤ) : ℝ := ∑ i ∈ F.space, if F.out i = U then F.wt i else 0

theorem sum_mass (f : Finset ℤ → ℝ) :
    F.value f = ∑ U ∈ A.powerset, F.mass U * f U := by
  simp only [value, mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq, if_pos (mem_powerset.mpr (F.sub i))]

def contains (U : Finset ℤ) : ℝ := F.value (fun Y => if U ⊆ Y then 1 else 0)

theorem sum_contains (U : Finset ℤ) :
    F.contains U = ∑ Y ∈ A.powerset.filter (U ⊆ ·), F.mass Y := by
  rw [contains, sum_mass, sum_filter]
  simp only [mul_ite, mul_one, mul_zero]

theorem mass_congr (h : ∀ U ⊆ A, F.contains U = G.contains U) (U : Finset ℤ) (hu : U ⊆ A) :
    F.mass U = G.mass U := by
  generalize he : A.card - U.card = n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    let S := A.powerset.filter (U ⊆ ·)
    have hU : U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hu, Subset.rfl⟩
    have hh : ∑ Y ∈ S.erase U, F.mass Y = ∑ Y ∈ S.erase U, G.mass Y := by
      apply sum_congr rfl
      intro Y hy
      obtain ⟨hne, hm⟩ := mem_erase.mp hy
      obtain ⟨hY, hs⟩ := mem_filter.mp hm
      have ha := mem_powerset.mp hY
      have hlt := card_lt_card (show U ⊂ Y from ⟨hs, fun hv => hne (Subset.antisymm hv hs)⟩)
      have := card_le_card ha
      exact ih (A.card-Y.card) (by omega) Y ha rfl
    have heq := h U hu
    rw [F.sum_contains, G.sum_contains, ← sum_erase_add S F.mass hU,
      ← sum_erase_add S G.mass hU, hh] at heq
    exact add_left_cancel heq

theorem value_congr (h : ∀ U ⊆ A, F.contains U = G.contains U) (f : Finset ℤ → ℝ) :
    F.value f = G.value f := by
  rw [F.sum_mass, G.sum_mass]
  exact sum_congr rfl fun U hu => by rw [F.mass_congr G h U (mem_powerset.mp hu)]

end Sample

/-- The subset of starts passing the mask. -/
def passed (A W : Finset ℤ) (b : Bool) (w : Signs) : Finset ℤ := A.filter (masked W b w)

/-- Independent acceptance on a specified subset of starts. -/
def thin (A : Finset ℤ) (w : Signs) : Finset ℤ := A.filter (fun x => w x = true)

def direct (P : Profile) (D A W : Finset ℤ) (b : Bool) : Sample A where
  ι := Finset ℤ
  space := D.powerset
  wt := siteMass P D
  out := fun U => passed A W b (signs U)
  sub := fun _ => filter_subset _ _

def staged (P p : Profile) (D A E : Finset ℤ) (b : Bool) : Sample A where
  ι := Finset ℤ × Finset ℤ
  space := D.powerset ×ˢ A.powerset
  wt := fun i => siteMass P D i.1 * siteMass p A i.2
  out := fun i => thin (passed A E b (signs i.1)) (signs i.2)
  sub := fun _ => (filter_subset _ _).trans (filter_subset _ _)

theorem staged_value (P p : Profile) (D A E : Finset ℤ) (b : Bool) (f : Finset ℤ → ℝ) :
    (staged P p D A E b).value f =
      siteMean P D (fun w => siteMean p A (fun v => f (thin (passed A E b w) v))) := by
  simp only [Sample.value, staged, siteMean, sum_product, mul_sum, mul_assoc]

variable {U A D W : Finset ℤ}

theorem sum_mono {V E : Finset ℤ} (h : U ⊆ A) (h' : V ⊆ E) :
    maskSum U V ⊆ maskSum A E := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_maskSum.mp hz
  exact mem_maskSum.mpr ⟨x, h hx, y, h' hy, rfl⟩

theorem passed_moment (P : Profile) (b : Bool) (hu : U ⊆ A) (hd : maskSum U W ⊆ D) :
    siteMean P D (fun w => if U ⊆ passed A W b w then 1 else 0) =
      ∏ z ∈ maskSum U W, colorProb b (P z) := by
  rw [← siteMean_cylinder P hd b]
  apply congrArg (siteMean P D)
  funext w
  have he : U ⊆ passed A W b w ↔ ∀ z ∈ maskSum U W, w z = b := by
    constructor
    · intro h z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_maskSum.mp hz
      exact (mem_filter.mp (h hx)).2 y hy
    · intro h x hx
      exact mem_filter.mpr ⟨hu hx, fun y hy => h _ (mem_maskSum.mpr ⟨x, hx, y, hy, rfl⟩)⟩
  simp only [he]

theorem thin_moment (p : Profile) (hu : U ⊆ A) (R : Finset ℤ) :
    siteMean p A (fun v => if U ⊆ thin R v then 1 else 0) =
      (∏ x ∈ U, p x) * (if U ⊆ R then 1 else 0) := by
  by_cases h : U ⊆ R
  · have he (v : Signs) : U ⊆ thin R v ↔ ∀ x ∈ U, v x = true :=
      ⟨fun h' x hx => (mem_filter.mp (h' hx)).2,
        fun h' x hx => mem_filter.mpr ⟨h hx, h' x hx⟩⟩
    simp only [he, if_pos h, mul_one]
    exact siteMean_cylinder p hu true
  · have hn (v : Signs) : ¬U ⊆ thin R v := fun h' => h (h'.trans (filter_subset _ _))
    simp only [if_neg h, if_neg (hn _), mul_zero, siteMean_const]

theorem staged_moment (P p : Profile) (b : Bool) (hu : U ⊆ A) (hd : maskSum U W ⊆ D) :
    (staged P p D A W b).contains U =
      (∏ x ∈ U, p x) * ∏ z ∈ maskSum U W, colorProb b (P z) := by
  rw [Sample.contains, staged_value]
  simp_rw [thin_moment p hu]
  rw [siteMean_const_mul, passed_moment P b hu hd]

#print axioms Sample.value_congr
#print axioms passed_moment
#print axioms staged_moment
end SumsetModerate
