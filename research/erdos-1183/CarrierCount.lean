import CarrierCountLattice
import CarrierCountPilot
import PilotTransferDifferences

/-!
# The local sampling bounds for weighted ideal lattices

This module combines the numerical and deterministic exclusion estimates
with the independent finite sign law. In sparse sampling the exceptional
probability is at most 2^(-5X). For a fixed good pilot it is at most
B^(-250), covering simultaneous restrictions of all available starts.
The deterministic statements and the general dependent-law inequality
are in CarrierCountLattice.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter PilotTransfer
open scoped Classical
noncomputable section

variable {δ B c ε C ν : ℝ} {θ : Params} {P : Profile} {D T : Finset ℤ}
  {b : Bool} {l a : ℤ} {N : ℕ}

/-- The sparse sampling corollary for every positive δ < 1. -/
theorem sparse_width (hd : 0 < δ) (hd' : δ < 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ (A : Finset ℤ) (P : Profile),
        A.card ≤ 2^X → (∀ z, 0 ≤ P z ∧ P z ≤ 1) → (∀ x ∈ A, P x ≤ p) →
        (∑ U ∈ A.powerset, if Large ((2:ℝ)^(δ*X)) U then siteMass P A U else 0) ≤
          (2:ℝ)^(-5*(X:ℝ)) := by
  obtain ⟨p,hp,hp',hgood⟩ := sparse_sampling hd hd'
  have hw := eventually_widthScale (show 0 < δ/4 by positivity)
    (by linarith) (by norm_num : (0:ℝ)<100)
  refine ⟨p,hp,hp',?_⟩
  filter_upwards [hgood,hw] with X hX hx
  intro A P hA hP hcap
  refine le_trans ?_ (hX A P hA hP hcap)
  have hr : ⌈(100:ℝ)*X⌉₊ = 100*X := by
    rw [show (100:ℝ)*X = ((100*X:ℕ):ℝ) by norm_num, Nat.ceil_natCast]
  rw [hr] at hx
  apply sum_le_sum
  intro U _
  by_cases h : Failure X (factorCut X) (supportCut X) ⌈δ/4*X/2⌉₊ (100*X) U
  · rw [if_pos h]
    split
    · exact le_rfl
    · exact siteMass_nonneg hP A U
  · have hle : (2:ℝ)^(3*(δ/4)*X) ≤ (2:ℝ)^(δ*X) := by
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hn := controls_iff.mp ((hx.controls h).mono Subset.rfl hle)
    rw [if_neg hn, if_neg h]


/-- Sparse sampling on arbitrary ambient sign domains, with the bound
on the maximum size of the active ideal intervals. -/
theorem sparse_site (hd : 0 < δ) (hd' : δ < 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ (A D : Finset ℤ) (P : Profile) (b : Bool),
        A.card ≤ 2^X → A ⊆ D → (∀ z, 0 ≤ P z ∧ P z ≤ 1) →
        (∀ x ∈ A, colorProb b (P x) ≤ p) →
        siteProb P D (fun w => ∃ K : Candidate,
          (∀ I ∈ WeightedPoset.ideals K.carrier, K.rank I ∈ A ∧ w (K.rank I) = b) ∧
          (2:ℝ)^(δ*X) < (WeightedLevel.D K.carrier:ℝ)) ≤ (2:ℝ)^(-5*(X:ℝ)) := by
  have he : 0 < δ/4 := by positivity
  have he' : δ/4 ≤ 1 := by linarith
  obtain ⟨hp,hp'⟩ := sparseRate_bounds he
  refine ⟨sparseRate (δ/4),hp,hp',?_⟩
  filter_upwards [eventually_widthScale he he' (by norm_num : (0:ℝ)<100),
    eventually_scale (decay_pos hp hp'),length_eventually he] with X hw hx hl
  intro A D P b hA hD hP hcap
  have hr : ⌈(100:ℝ)*X⌉₊ = 100*X := by
    rw [show (100:ℝ)*X = ((100*X:ℕ):ℝ) by norm_num, Nat.ceil_natCast]
  rw [hr] at hw
  let k := ⌈δ/4*X/2⌉₊
  have h : (signSample A D 0 b hP).Tests X (factorCut X) (supportCut X) k
      (100*X) ((sparseRate (δ/4))^k) (sparseRate (δ/4)) :=
    signSample_sparse hP (fun x hu => by simpa using hD hu)
      (fun x hu => by simpa using hcap x hu)
  have hh := h.sparse he he' hx hA hl (Nat.le_ceil _)
  rw [signSample_prob] at hh
  refine le_trans (siteProb_mono hP (D := D) (F := fun w =>
    Failure X (factorCut X) (supportCut X) k (100*X) (retained A 0 b w)) ?_) hh
  rintro w ⟨K,hk,hwidth⟩
  by_contra hsafe
  have hav : Available (retained A 0 b w) K := by
    intro z hz
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨(hk I hI).1,by simpa using (hk I hI).2⟩
  have hle : (2:ℝ)^(3*(δ/4)*X) ≤ (2:ℝ)^(δ*X) := by
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact hwidth.not_ge ((hw.controls hsafe K hav).2.trans hle)

/-- The non-probabilistic implication for a set of starts at the local scale. -/
theorem local_controls (hB : 2 ≤ B) (hc : 0 < c) (hν : 20000*c ≤ ν)
    (hw : WidthScale (localX B) (rectangleSize (localX B) (1-θ.p)) (2*c))
    {Y : Finset ℤ} (h : ¬localFailure B c θ Y) :
    Controls Y (B^ν) := by
  have hl : ⌈(2*c)*localX B/2⌉₊ = localLength B c := by
    unfold localLength
    rw [show 2*c*localX B/2 = c*localX B by ring]
  refine Controls.mono (Z := Y) (Y := Y) ?_ Subset.rfl (local_size hB hc hν)
  apply hw.controls
  rw [hl]
  exact h

theorem local_width_scale (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) :
    ∀ᶠ B : ℝ in atTop,
      WidthScale (localX B) (rectangleSize (localX B) (1-θ.p)) (2*c) := by
  obtain ⟨hp,hp'⟩ := profile_bounds θ
  have hl : 0 < logb 2 (1/(1-θ.p)) := by
    rw [one_div,logb_inv]
    exact neg_pos.mpr (logb_neg (by norm_num) hp hp')
  exact localX_atTop.eventually (eventually_widthScale (by positivity : 0 < 2*c)
    (by linarith) (show 0 < 100 / logb 2 (1/(1-θ.p)) by positivity))

/-- Conditional probability bound for every subset of the retained
starts at once. The size, shift and ambient domain are arbitrary.
The inequality is valid in particular for ν=10⁻¹⁰, c=ν/20000. -/
theorem local_width (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) (hν : 20000*c ≤ ν)
    (he : 0 < ε) (he' : ε ≤ c/4) (hC : 0 < C) (hCc : 20 ≤ C*c) :
    ∀ᶠ B : ℝ in atTop, ∀ (D : Finset ℤ) (P : Profile) (l a : ℤ) (b : Bool) (N : ℕ),
      (N:ℝ) ≤ B^50 → (∀ x ∈ sites l N, x+a ∈ D) →
      (∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p) →
      LocalPilot ε C θ b P (l+a) N (localLength B c) →
      siteMean P D (fun w =>
        if ∃ Y ⊆ retained (sites l N) a b w, Large (B^ν) Y then 1 else 0) ≤
        B^(-250:ℝ) := by
  filter_upwards [eventually_ge_atTop 2,eventually_localScale θ hc,
    local_width_scale θ hc hc'] with B hB hs hw
  intro D P l a b N hN hD hP h
  exact local_adaptive_bound hs hN hD hP he he' hC hCc h (Large (B^ν))
    (fun _ _ hg => controls_iff.mp (local_controls hB hc hν hw hg))

/-- The extra mask can be chosen after revealing all signs. No union
bound over masks, and no conditioning on the chosen mask, is needed. -/
theorem available_mask {w : Signs} {K : Candidate} (ha : a ∈ T)
    (hk : K.Admissible l N (masked T b w)) :
    Available (retained (sites l N) a b w) K := by
  intro z hz
  obtain ⟨I,hI,rfl⟩ := mem_image.mp hz
  obtain ⟨hl,hu,hm⟩ := hk I hI
  exact mem_filter.mpr ⟨mem_sites.mpr ⟨hl,hu⟩,hm a ha⟩

theorem adaptive_masks (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) (hν : 20000*c ≤ ν)
    (he : 0 < ε) (he' : ε ≤ c/4) (hC : 0 < C) (hCc : 20 ≤ C*c) :
    ∀ᶠ B : ℝ in atTop, ∀ (D : Finset ℤ) (P : Profile) (l a : ℤ) (b : Bool) (N : ℕ),
      (N:ℝ) ≤ B^50 → (∀ x ∈ sites l N, x+a ∈ D) →
      (∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p) →
      LocalPilot ε C θ b P (l+a) N (localLength B c) →
      siteMean P D (fun w =>
        if ∃ (T : Finset ℤ) (K : Candidate), a ∈ T ∧ K.Admissible l N (masked T b w) ∧
          B^ν < (WeightedLevel.D K.carrier:ℝ) then 1 else 0) ≤ B^(-250:ℝ) := by
  filter_upwards [local_width θ hc hc' hν he he' hC hCc] with B hB
  intro D P l a b N hN hD hP h
  have hp (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨θ.p_pos.le.trans (hP z).1,(hP z).2.trans (sub_le_self _ θ.p_pos.le)⟩
  refine le_trans (siteMean_mono hp D ?_) (hB D P l a b N hN hD hP h)
  intro w
  by_cases hm : ∃ (T : Finset ℤ) (K : Candidate), a ∈ T ∧ K.Admissible l N (masked T b w) ∧
      B^ν < (WeightedLevel.D K.carrier:ℝ)
  · rw [if_pos hm]
    obtain ⟨T,K,ha,hk,hsize⟩ := hm
    have hh : ∃ Y ⊆ retained (sites l N) a b w, Large (B^ν) Y :=
      ⟨_,Subset.rfl,K,available_mask ha hk,hsize⟩
    rw [if_pos hh]
  · rw [if_neg hm]
    split <;> norm_num

end
end CarrierCount

#print axioms CarrierCount.sparse_width
#print axioms CarrierCount.sparse_site
#print axioms CarrierCount.local_width
#print axioms CarrierCount.adaptive_masks