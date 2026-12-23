import SumsetModerateLaw

/-!
# Exposure of isolated translates

The full random set of available starts has exactly the same law
as a two-stage experiment. First test the remaining translates.
Then retain the passing starts by independent Bernoulli decisions
of probabilities given by the product on the isolated shifts.
The proof compares all inclusion events, including the empty one.
Any linear expected bound for independent sparse retention then
applies to the masked experiment. The objective need not be additive.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace SumsetModerate

variable {U W S A : Finset ℤ} {P : Profile} {J : Window} {b : Bool} {n : ℕ}

/-- Pairwise separation at the indicated window length. -/
def Separated (S : Finset ℤ) (n : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → x+n ≤ y

/-- Every selected shift is isolated even from the unselected shifts. -/
def Isolated (S W : Finset ℤ) (n : ℕ) : Prop :=
  S ⊆ W ∧ ∀ x ∈ S, ∀ y ∈ W, x ≠ y → x+n ≤ y ∨ y+n ≤ x

theorem Isolated.unique (h : Isolated S W J.n) {x y s t : ℤ}
    (hx : x ∈ J.points) (hy : y ∈ J.points)
    (hs : s ∈ S) (ht : t ∈ W) (he : x+s = y+t) : x = y ∧ s = t := by
  by_cases heq : s = t
  · exact ⟨by omega, heq⟩
  have hsep := h.2 _ hs _ ht heq
  have h₁ := Window.mem_points.mp hx
  have h₂ := Window.mem_points.mp hy
  omega

theorem Isolated.split (h : Isolated S W J.n) (hu : U ⊆ J.points) :
    maskSum U W = maskSum U S ∪ maskSum U (W \ S) ∧
    Disjoint (maskSum U S) (maskSum U (W \ S)) := by
  constructor
  · apply Subset.antisymm
    · intro z hz
      obtain ⟨x, hx, t, ht, rfl⟩ := mem_maskSum.mp hz
      by_cases hm : t ∈ S
      · exact mem_union.mpr (.inl (mem_maskSum.mpr ⟨x, hx, t, hm, rfl⟩))
      · exact mem_union.mpr (.inr (mem_maskSum.mpr ⟨x, hx, t, mem_sdiff.mpr ⟨ht, hm⟩, rfl⟩))
    · exact union_subset (sum_mono Subset.rfl h.1) (sum_mono Subset.rfl sdiff_subset)
  · apply disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨x, hx, s, hs, rfl⟩ := mem_maskSum.mp h₁
    obtain ⟨y, hy, t, ht, he⟩ := mem_maskSum.mp h₂
    obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
    have heq := (h.unique (hu hx) (hu hy) hs ht he.symm).2
    exact hn (heq ▸ hs)

/-- Factorization for any collection of starts, not just a single rank. -/
theorem Isolated.product (h : Isolated S W J.n) (hu : U ⊆ J.points)
    (P : Profile) (b : Bool) :
    (∏ z ∈ maskSum U W, colorProb b (P z)) =
      (∏ x ∈ U, maskProduct P S b x) * ∏ z ∈ maskSum U (W \ S), colorProb b (P z) := by
  obtain ⟨he, hd⟩ := h.split hu
  rw [he, prod_union hd]
  let add : ℤ × ℤ → ℤ := fun p => p.1 + p.2
  have hsum : maskSum U S = (U ×ˢ S).image add := by
    ext z
    rw [mem_maskSum, mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩
    · rintro ⟨⟨x,y⟩, hxy, rfl⟩
      exact ⟨x, (mem_product.mp hxy).1, y, (mem_product.mp hxy).2, rfl⟩
  have hi : Set.InjOn add (↑(U ×ˢ S) : Set (ℤ × ℤ)) := by
    rintro ⟨x,s⟩ hx ⟨y,t⟩ hy heq
    obtain ⟨hx,hs⟩ := mem_product.mp hx
    obtain ⟨hy,ht⟩ := mem_product.mp hy
    obtain ⟨h₁, h₂⟩ := h.unique (hu hx) (hu hy) hs (h.1 ht) heq
    exact Prod.ext h₁ h₂
  rw [hsum, prod_image hi, prod_product]
  rfl

theorem Isolated.exposure (h : Isolated S W J.n) (P : Profile) (b : Bool)
    (f : Finset ℤ → ℝ) :
    siteMean P (maskSites W J.l J.n) (fun w => f (passed J.points W b w)) =
      siteMean P (maskSites W J.l J.n) (fun w =>
        siteMean (maskProduct P S b) J.points
          (fun v => f (thin (passed J.points (W \ S) b w) v))) := by
  rw [← staged_value]
  apply Sample.value_congr (direct P (maskSites W J.l J.n) J.points W b)
  intro U hu
  have hd : maskSum U W ⊆ maskSites W J.l J.n := by
    intro z hz
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_maskSum.mp hz
    exact mem_maskSites (hu hx) ht
  have he := (sum_mono (Subset.rfl : U ⊆ U) (sdiff_subset : W \ S ⊆ W)).trans hd
  exact (passed_moment P b hu hd).trans
    ((h.product hu P b).trans (staged_moment P (maskProduct P S b) b hu he).symm)

private theorem thin_restrict (p : Profile) {R : Finset ℤ} (hr : R ⊆ A)
    (f : Finset ℤ → ℝ) :
    siteMean p A (fun v => f (thin R v)) = siteMean p R (fun v => f (thin R v)) := by
  have h : DependsOn R (fun v => f (thin R v)) := by
    intro w v he
    apply congrArg f
    ext x
    by_cases hx : x ∈ R
    · simp only [thin, mem_filter, he x hx]
    · simp [thin, hx]
  exact h.enlarge p hr

private theorem thin_count (p : Profile) (A : Finset ℤ) :
    siteMean p A (fun v => ((thin A v).card : ℝ)) = ∑ x ∈ A, p x := by
  have hh (v : Signs) : ((thin A v).card : ℝ) =
      ∑ x ∈ A, if v x = true then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [hh]
  rw [siteMean_sum]
  apply sum_congr rfl
  intro x hx
  simpa [colorProb] using siteMean_cylinder p (singleton_subset_iff.mpr hx) true

theorem passed_count (P : Profile) (J : Window) (W : Finset ℤ) (b : Bool) :
    siteMean P (maskSites W J.l J.n) (fun w => ((passed J.points W b w).card : ℝ)) =
      ∑ x ∈ J.points, maskProduct P W b x := by
  have hh (w : Signs) : ((passed J.points W b w).card : ℝ) =
      ∑ x ∈ J.points, if masked W b w x then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [hh]
  rw [siteMean_sum]
  exact sum_congr rfl fun _ hx => masked_probability P W b hx

theorem Isolated.bound (h : Isolated S W J.n) (hp : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (f : Finset ℤ → ℝ) {C : ℝ}
    (hs : ∀ R ⊆ J.points, siteMean (maskProduct P S b) R (fun v => f (thin R v)) ≤
      C * ∑ x ∈ R, maskProduct P S b x) :
    siteMean P (maskSites W J.l J.n) (fun w => f (passed J.points W b w)) ≤
      C * ∑ x ∈ J.points, maskProduct P W b x := by
  rw [← passed_count, h.exposure P b f, h.exposure P b (fun R => (R.card : ℝ)),
    ← siteMean_const_mul]
  apply siteMean_mono hp
  intro w
  let R := passed J.points (W \ S) b w
  have hr : R ⊆ J.points := filter_subset _ _
  rw [thin_restrict _ hr f, thin_restrict _ hr (fun X => (X.card : ℝ)), thin_count]
  exact hs R hr

#print axioms Isolated.exposure
#print axioms passed_count
#print axioms Isolated.bound
end SumsetModerate
