import CarrierCountRates
import PilotTransferMasks

/-!
# Independent signs on a translated carrier

We take a sample directly from the finite sign law used in the pilot
transfer. The underlying signs can include arbitrary extra sites. The
event bound also applies simultaneously to every subset of the starts
surviving a chosen shift, even if a later choice depends on the signs.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter PilotTransfer
open scoped Classical
noncomputable section

variable {A D U : Finset ℤ} {P : Profile} {b : Bool} {a : ℤ}
  {X H M ℓ r : ℕ} {piBound θ : ℝ}

/-- Retained starts on the carrier A for a color b and shift a. -/
def retained (A : Finset ℤ) (a : ℤ) (b : Bool) (w : Signs) : Finset ℤ :=
  A.filter fun x => w (x + a) = b

def signSample (A D : Finset ℤ) (a : ℤ) (b : Bool) {P : Profile}
    (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) : Sample (Finset ℤ) A where
  space := D.powerset
  mass := siteMass P D
  sites := fun V => retained A a b (signs V)
  positive := fun V _ => siteMass_nonneg hP D V
  subset := fun _ _ => filter_subset _ _

variable (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)

theorem signSample_prob (p : Finset ℤ → Prop) :
    (signSample A D a b hP).prob p =
      siteMean P D (fun w => if p (retained A a b w) then 1 else 0) := by
  unfold Sample.prob siteMean signSample
  apply sum_congr rfl
  intro V _
  simp only [mul_ite,mul_one,mul_zero]

theorem signSample_contains (hD : ∀ x ∈ A, x+a ∈ D) (hu : U ⊆ A) (b : Bool) :
    (signSample A D a b hP).contains U = ∏ x ∈ U, colorProb b (P (x+a)) := by
  let V := U.image (fun x => x+a)
  have hv : V ⊆ D := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hD x (hu hx)
  have he (w : Signs) : U ⊆ retained A a b w ↔ ∀ z ∈ V, w z = b := by
    rw [show V = U.image (fun x => x+a) from rfl, forall_mem_image]
    exact ⟨fun h x hx => (mem_filter.mp (h hx)).2,
      fun h _ hx => mem_filter.mpr ⟨hu hx,h hx⟩⟩
  unfold Sample.contains
  rw [signSample_prob]
  simp_rw [he]
  rw [siteMean_cylinder P hv]
  exact prod_image fun _ _ _ _ h => add_right_cancel h

theorem signSample_power (hD : ∀ x ∈ A, x+a ∈ D) (hu : U ⊆ A)
    (ht : ∀ x ∈ A, colorProb b (P (x+a)) ≤ θ) :
    (signSample A D a b hP).contains U ≤ θ ^ U.card := by
  rw [signSample_contains hP hD hu,← prod_const]
  apply Finset.prod_le_prod
  · intro x _
    cases b
    · exact sub_nonneg.mpr (hP _).2
    · exact (hP _).1
  · exact fun x hx => ht x (hu hx)

/-- For independent sampling one common retention cap gives all three
tests, with no separate progression information. -/
theorem signSample_sparse (hD : ∀ x ∈ A, x+a ∈ D)
    (ht : ∀ x ∈ A, colorProb b (P (x+a)) ≤ θ) :
    (signSample A D a b hP).Tests X H M ℓ r (θ^ℓ) θ := by
  refine ⟨?_,fun _ hu _ _ => signSample_power hP hD hu ht,
    fun _ hu _ => signSample_power hP hD hu ht⟩
  rintro U hu ⟨u,d,hd,rfl⟩
  simpa only [progression_card u ℓ hd] using signSample_power hP hD hu ht

theorem signSample_ap (hD : ∀ x ∈ A, x+a ∈ D) {u : ℤ} {d : ℕ}
    (hd : 0 < d) (hu : progression u d ℓ ⊆ A) (b : Bool) :
    (signSample A D a b hP).contains (progression u d ℓ) = ap b d ℓ (u+a) P := by
  rw [signSample_contains hP hD hu]
  unfold progression ap
  have inj : Function.Injective (fun j : ℕ => u + (↑(j*d):ℤ)) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (by exact_mod_cast add_left_cancel h)
  rw [prod_image inj.injOn]
  apply prod_congr rfl
  intro j _
  rw [add_right_comm u _ a]

/-- On a good pilot the progression product is known separately. -/
theorem signSample_conditional (hD : ∀ x ∈ A, x+a ∈ D)
    (ht : ∀ x ∈ A, colorProb b (P (x+a)) ≤ θ)
    (ha : ∀ (u : ℤ) (d : ℕ), 0 < d → progression u d ℓ ⊆ A →
      ap b d ℓ (u+a) P ≤ piBound) :
    (signSample A D a b hP).Tests X H M ℓ r piBound θ := by
  refine ⟨?_,fun _ hu _ _ => signSample_power hP hD hu ht,
    fun _ hu _ => signSample_power hP hD hu ht⟩
  rintro U hu ⟨u,d,hd,rfl⟩
  rw [signSample_ap hP hD hd hu]
  exact ha u d hd hu

include hP in
theorem conditional_signs_bound {c C : ℝ}
    (hD : ∀ x ∈ A, x+a ∈ D) (hA : A.card ≤ 2^X)
    (hx : Scale X (decay θ)) (hl : 2 ≤ ℓ)
    (ht : 0 < θ) (ht' : θ < 1)
    (hcap : ∀ x ∈ A, colorProb b (P (x+a)) ≤ θ)
    (hC : 0 < C) (hCc : 20 ≤ C*c) (hc : c * X ≤ ℓ)
    (ha : ∀ (u : ℤ) (d : ℕ), 0 < d → progression u d ℓ ⊆ A →
      ¬longFailure C b d ℓ (u+a) P) :
    siteMean P D (fun w =>
      if Failure X (factorCut X) (supportCut X) ℓ (rectangleSize X θ) (retained A a b w)
      then 1 else 0) ≤ (2:ℝ)^(-5*(X:ℝ)) := by
  have h : (signSample A D a b hP).Tests X (factorCut X) (supportCut X) ℓ
      (rectangleSize X θ) ((2:ℝ)^(-(C*ℓ))) θ :=
    signSample_conditional hP hD hcap (fun u d hd hu => not_lt.mp (ha u d hd hu))
  have hh := h.conditional hx hA hl ht ht' hC hCc hc
  rw [signSample_prob] at hh
  exact hh

/-- On an unshifted carrier with positive color the available set is
exactly the sampled subset. -/
theorem unshifted_sample (p : Finset ℤ → Prop) :
    (signSample A A 0 true hP).prob p =
      ∑ U ∈ A.powerset, if p U then siteMass P A U else 0 := by
  apply sum_congr rfl
  intro U hU
  have h : retained A 0 true (signs U) = U := by
    have hu : U ⊆ A := mem_powerset.mp hU
    ext z
    simp only [retained,mem_filter,add_zero,signs,decide_eq_true_eq]
    exact ⟨And.right,fun hz => ⟨hu hz,hz⟩⟩
  change (if p (retained A 0 true (signs U)) then siteMass P A U else 0) = _
  rw [h]

include hP in
theorem sparse_signs_bound {η : ℝ} (he : 0 < η) (he' : η ≤ 1)
    (hA : A.card ≤ 2^X) (hx : Scale X (decay (sparseRate η))) (hl : 2 ≤ ℓ)
    (hc : η * X / 2 ≤ ℓ) (hcap : ∀ x ∈ A, P x ≤ sparseRate η) :
    (∑ U ∈ A.powerset, if Failure X (factorCut X) (supportCut X) ℓ (100*X) U
      then siteMass P A U else 0) ≤ (2:ℝ)^(-5*(X:ℝ)) := by
  have h : (signSample A A 0 true hP).Tests X (factorCut X) (supportCut X) ℓ
      (100*X) ((sparseRate η)^ℓ) (sparseRate η) :=
    signSample_sparse hP (fun x hu => by simpa using hu)
      (fun x hu => by simpa [colorProb] using hcap x hu)
  have hh := h.sparse he he' hx hA hl hc
  rw [unshifted_sample] at hh
  exact hh

/-- Sparse sampling with η = δ/4, uniformly over carriers and retention
profiles. The event is the failure of any of the three deterministic tests. -/
theorem sparse_sampling {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ (A : Finset ℤ) (P : Profile),
        A.card ≤ 2^X → (∀ z, 0 ≤ P z ∧ P z ≤ 1) → (∀ x ∈ A, P x ≤ p) →
        (∑ U ∈ A.powerset, if Failure X (factorCut X) (supportCut X)
          ⌈(δ/4)*X/2⌉₊ (100*X) U then siteMass P A U else 0) ≤ (2:ℝ)^(-5*(X:ℝ)) := by
  have he : 0 < δ/4 := by positivity
  obtain ⟨ht,ht'⟩ := sparseRate_bounds he
  refine ⟨sparseRate (δ/4),ht,ht',?_⟩
  have hlarge : ∀ᶠ X : ℕ in atTop, 4 / (δ/4) ≤ (X:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_scale (decay_pos ht ht'),hlarge] with X hx hbound
  intro A P hA hP hc
  refine sparse_signs_bound hP he (by linarith) hA hx ?_ (Nat.le_ceil _) hc
  have hm := (div_le_iff₀' he).mp hbound
  have hl : (2:ℝ) ≤ (⌈(δ/4)*X/2⌉₊:ℝ) :=
    le_trans (by linarith) (Nat.le_ceil _)
  exact_mod_cast hl

end
end CarrierCount

#print axioms CarrierCount.conditional_signs_bound
#print axioms CarrierCount.sparse_sampling