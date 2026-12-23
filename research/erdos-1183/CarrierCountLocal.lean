import CarrierCountLocalScale
import CarrierCountSigns
import CarrierCountStrict

/-!
# Conditional failure probabilities on a shifted interval

The hypothesis on the fixed pilot concerns only long progressions in
the shifted interval. The ambient sign set can include other sites. A
single event of probability at most B^(-250) covers every adaptive
restriction of the retained starts. No union over the extra shifts is
needed. Passing from the three tests to a lattice-width conclusion
requires a separate deterministic bound.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter PilotTransfer
open scoped Classical
noncomputable section

/-- The three tests at the local parameters. -/
def localFailure (B c : ℝ) (θ : Params) :=
  Failure (localX B) (factorCut (localX B)) (supportCut (localX B))
    (localLength B c) (rectangleSize (localX B) (1-θ.p))

/-- The pilot estimate is only required where the progression fits. -/
def LocalPilot (ε C : ℝ) (θ : Params) (b : Bool) (P : Profile)
    (u : ℤ) (N ℓ : ℕ) : Prop :=
  ∀ x d, Long ε θ d ℓ → (∀ j < ℓ, x + (↑(j*d):ℤ) ∈ sites u N) →
    ¬longFailure C b d ℓ x P

variable {B c ε C : ℝ} {θ : Params} {P : Profile} {D : Finset ℤ}
  {b : Bool} {l a u : ℤ} {N d ℓ : ℕ}

private theorem step_bound (hl : 2 ≤ ℓ) (h : progression u d ℓ ⊆ sites l N) :
    d ≤ N := by
  have h₀ : u ∈ sites l N := h (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
  have h₁ : u + (d:ℤ) ∈ sites l N := h (mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩)
  rw [mem_sites] at h₀ h₁
  omega

theorem LocalPilot.ap (h : LocalPilot ε C θ b P (l+a) N (localLength B c))
    (hscale : LocalScale B c θ) (hN : (N:ℝ) ≤ B^50) (he : 0 < ε) (he' : ε ≤ c/4)
    (hd : 0 < d) (hu : progression u d (localLength B c) ⊆ sites l N) :
    ¬longFailure C b d (localLength B c) (u+a) P := by
  have hd' : (d:ℝ) ≤ B^50 := le_trans (by exact_mod_cast step_bound hscale.length hu) hN
  apply h (u+a) d (hscale.long_step he he' hd hd')
  intro j hj
  have hm : u + (↑(j*d):ℤ) ∈ sites l N := hu (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  rw [mem_sites] at hm ⊢
  omega

private theorem colors_bound (hp : θ.p ≤ P u ∧ P u ≤ 1 - θ.p) (b : Bool) :
    colorProb b (P u) ≤ 1 - θ.p := by
  cases b
  · exact sub_le_sub_left hp.1 _
  · exact hp.2

/-- An explicit conditional local bound under the finite independent
sign law. -/
theorem local_failure_bound (hscale : LocalScale B c θ)
    (hN : (N:ℝ) ≤ B^50) (hD : ∀ x ∈ sites l N, x+a ∈ D)
    (hP : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (he : 0 < ε) (he' : ε ≤ c/4) (hC : 0 < C) (hc : 20 ≤ C*c)
    (h : LocalPilot ε C θ b P (l+a) N (localLength B c)) :
    siteMean P D (fun w =>
      if localFailure B c θ (retained (sites l N) a b w) then 1 else 0) ≤
      B^(-250:ℝ) := by
  have hp (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨θ.p_pos.le.trans (hP z).1,(hP z).2.trans (sub_le_self _ θ.p_pos.le)⟩
  have hA : (sites l N).card ≤ 2^localX B := by
    rw [sites_card]
    exact localX_card hscale.large hN
  obtain ⟨ht,ht'⟩ := profile_bounds θ
  refine le_trans ?_ (localX_rate hscale.large)
  exact conditional_signs_bound hp hD hA hscale.exponent hscale.length ht ht'
    (fun _ _ => colors_bound (hP _) b) hC hc (localLength_le B c)
    (fun _ _ hd hu => h.ap hscale hN he he' hd hu)

/-- All adaptive restrictions are covered by the same exceptional set.
The deterministic bound is isolated in the single hypothesis hsafe. -/
theorem local_adaptive_bound (hscale : LocalScale B c θ)
    (hN : (N:ℝ) ≤ B^50) (hD : ∀ x ∈ sites l N, x+a ∈ D)
    (hP : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (he : 0 < ε) (he' : ε ≤ c/4) (hC : 0 < C) (hc : 20 ≤ C*c)
    (h : LocalPilot ε C θ b P (l+a) N (localLength B c))
    (bad : Finset ℤ → Prop)
    (hsafe : ∀ Y ⊆ sites l N, ¬localFailure B c θ Y → ¬bad Y) :
    siteMean P D (fun w =>
      if ∃ Z ⊆ retained (sites l N) a b w, bad Z then 1 else 0) ≤ B^(-250:ℝ) := by
  have hp (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨θ.p_pos.le.trans (hP z).1,(hP z).2.trans (sub_le_self _ θ.p_pos.le)⟩
  refine le_trans (siteMean_mono hp D ?_) (local_failure_bound hscale hN hD hP he he' hC hc h)
  intro w
  by_cases hz : ∃ Z ⊆ retained (sites l N) a b w, bad Z
  · rw [if_pos hz]
    obtain ⟨Z,hZ,hb⟩ := hz
    have hf : localFailure B c θ Z := by
      by_contra hg
      exact hsafe Z (hZ.trans (filter_subset _ _)) hg hb
    have hu : localFailure B c θ (retained (sites l N) a b w) := failure_mono hZ hf
    rw [if_pos hu]
  · rw [if_neg hz]
    split <;> norm_num

/-- The starting scale is uniform in the ambient law, interval and shift. -/
theorem eventually_local_failure (θ : Params) (hc : 0 < c)
    (he : 0 < ε) (he' : ε ≤ c/4) (hC : 0 < C) (hCc : 20 ≤ C*c) :
    ∀ᶠ B : ℝ in atTop, ∀ (D : Finset ℤ) (P : Profile) (l a : ℤ) (b : Bool) (N : ℕ),
      (N:ℝ) ≤ B^50 → (∀ x ∈ sites l N, x+a ∈ D) →
      (∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p) →
      LocalPilot ε C θ b P (l+a) N (localLength B c) →
      siteMean P D (fun w =>
        if localFailure B c θ (retained (sites l N) a b w) then 1 else 0) ≤
        B^(-250:ℝ) := by
  filter_upwards [eventually_localScale θ hc] with B hs
  intro D P l a b N hN hD hP h
  exact local_failure_bound hs hN hD hP he he' hC hCc h

end
end CarrierCount

#print axioms CarrierCount.local_failure_bound
#print axioms CarrierCount.local_adaptive_bound
#print axioms CarrierCount.eventually_local_failure