import MaskInductionPlan

/-!
# The mask induction from earlier estimates

This file eliminates band selection, assignment, numerical stopping
rules, packing, and window construction from the hypotheses. The
remaining inputs consist of the two progression estimates, the
separated-shifts estimate, and the local cost of removing levels on
which the retained conditions fail. Every enlargement of a constant is
uniform in the profile, mask, ambient interval and sign realization.
-/

set_option autoImplicit false
open Finset PilotTransfer PilotRegular
open scoped Classical
noncomputable section

namespace MaskInduction

variable {n d : ℕ} {A : DefectSystem} {Λ : Finset ℕ} {c s : Scale} {κ M : ℝ}
    {P : Profile} {T : Finset ℤ} {I : Window} {E : Exceptions}
    {ε α : ℝ} {θ : Params}

def pilotCost (A : DefectSystem) (Λ : Finset ℕ) :=
  cost (A.weight Λ) (r₀ A.θ)

theorem pilotCost_one (A : DefectSystem) (Λ : Finset ℕ) (P : Profile) (z : ℤ) :
    1 ≤ orbit (pilotCost A Λ) P z :=
  (weight_regular A Λ (Nat.cast_pos.mp (r₀_pos A.θ)) P).one_le z

/-- The inputs involving unmarked levels are properties at individual
centers. No product of the candidate is chosen here. -/
def Removal (A : DefectSystem) (Λ : Finset ℕ) (n d : ℕ) (c : Scale)
    (P : Profile) : Prop :=
  ∀ I : Window, ∀ T : Finset ℤ, I.valid (sites 0 (n+1)) T →
    c.cutoff < I.n → ¬ HasRun T c.K →
      ∃ E : Exceptions,
        E.Local A.θ c I T P (orbit (pilotCost A Λ) P) A.b ∧
        ∀ w (H : Candidate), H.Admissible I.l I.n (masked T A.b w) →
          Retained A Λ c d P T E w H

structure Earlier (A : DefectSystem) (Λ : Finset ℕ) (n d : ℕ) (c : Scale)
    (P : Profile) : Prop where
  progressions : Progressions A.θ c (sites 0 (n+1)) P (orbit (pilotCost A Λ) P) A.b
  clean : CleanProgressions A Λ P c.K c.C
  removal : Removal A Λ n d c P

theorem Window.box (hi : I.valid (sites 0 (n+1)) T) : I.n ≤ n+1 := by
  rw [← I.card_points,← sites_card 0 (n+1)]
  apply card_le_card
  intro x hx
  exact hi.2.2 (mem_biUnion.mpr ⟨0,hi.1,by simpa [Window.points] using hx⟩)


theorem Window.valid.box (hi : I.valid (sites 0 (n+1)) T) : I.n ≤ n+1 :=
  Window.box hi

theorem Earlier.estimates (h : Earlier A Λ n d c P)
    (hr : (n+1)^200 ≤ A.R) (hk : Calibrated A.θ c κ) (hcut : 800 ≤ κ * Real.sqrt d)
    (hs : Stability A.θ s)
    (hx : 12 * stepFactor A.θ s c c.C (reserve A.θ c 22) ≤ M)
    (he : Exposed A.θ (c.enlarge M) (sites 0 (n+1)) P A.b) :
    LocalEstimates A.θ (c.enlarge M) d (sites 0 (n+1)) P (pilotCost A Λ) A.b := by
  refine ⟨?_,he,?_⟩
  · intro I T hi k hK a e ha hlen
    refine (h.progressions I T hi k hK a e ha hlen).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (c.le_enlarge M) (Real.rpow_nonneg (by norm_num) _))
      (Window.weight_nonneg (pilotCost_one _ _ _) _)
  intro I T hi hl hn
  obtain ⟨E,hE,hR⟩ := h.removal I T hi hl hn
  refine ⟨E,⟨hE.inside,hE.positive,?_,hE.controls⟩,?_⟩
  · intro x hx
    exact (hE.mean x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (c.le_enlarge M) (decay_pos _ _).le)
      (zero_le_one.trans (pilotCost_one A Λ P x)))
  intro w H hH B hb S R hf
  have hp : Retained A Λ (c.enlarge M) d P T E w H := hR w H hH
  obtain ⟨Z,hZ⟩ := hp.plan hb (R := R) hf hcut
  have hk' : Calibrated A.θ (c.enlarge M) κ := ⟨hk.positive,hk.small,hk.large,hk.inv⟩
  exact ⟨Z,hZ.valid hk' hH hi.1 ((Nat.pow_le_pow_left (Window.box hi) 200).trans hr)
    hs c.pos.le h.clean (hx.trans (le_max_right _ _))⟩

/-- A uniform separated-shifts lemma beyond fixed thresholds. -/
def Separation (θ : Params) :=
  ∃ N : ℕ, ∃ C : ℝ, ∀ s : Scale, N ≤ s.K → C ≤ s.C →
    ∀ (D : Finset ℤ) (P : Profile), (∀ z, θ.p ≤ P z ∧ P z ≤ 1-θ.p) →
      ∀ b : Bool, Exposed θ s D P b

/-- Earlier estimates can be taken at a sufficiently large K and an
arbitrary fixed dyadic reciprocal cutoff d. Only a finite range of dyadic
pilot tests is used at each ambient length. -/
def Previous (ε α : ℝ) (θ : Params) : Prop :=
  ∃ (he : 0 < ε) (he' : ε ≤ 1), ∀ (d N : ℕ), 2 < d → (∃ a : ℕ, d = 2^a) →
    ∃ c : Scale, N ≤ c.K ∧ ∀ n : ℕ, ∃ R ≥ (n+1)^200, ∀ (X : Pilot) (b : Bool),
      X.Stationary → InRange θ X → Tests ε α θ R b X →
      ∃ Λ : Finset ℕ, (∀ j ∈ Λ, θ.c0 ≤ (2:ℝ)^j) ∧
        ∀ ω ∈ X.support, Earlier (DefectSystem.mk ε α θ R b he he') Λ n d c (X.profile ω)

theorem Previous.transfer (h : Previous ε α θ) (hsep : Separation θ) :
    TransferAt ε α θ := by
  obtain ⟨he,he',h⟩ := h
  obtain ⟨N,C,hsep⟩ := hsep
  let κ := xi θ / 10^14
  have hκ : 0 < κ := div_pos (xi_pos θ) (by norm_num)
  obtain ⟨d,hd,hdy,hcut,_⟩ := Band.cutoff_exists hκ
  obtain ⟨m,hm⟩ := exists_nat_gt (1/κ)
  obtain ⟨c,hK,hc⟩ := h d (max N (max 2 m)) hd hdy
  obtain ⟨hN,hK⟩ := max_le_iff.mp hK
  obtain ⟨hK,hkm⟩ := max_le_iff.mp hK
  have hk : Calibrated θ c κ := by
    refine ⟨hκ,le_rfl,hK,?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr c.positive),mul_comm]
    exact (div_le_iff₀ hκ).mp (hm.le.trans (Nat.cast_le.mpr hkm))
  obtain ⟨u,hs⟩ := stable_scale θ
  let s := c.enlarge u
  let M := max (max C (12 * stepFactor θ s c c.C (reserve θ c 22)))
    (max 21172 (2 + 96*(d:ℝ)))
  have hM : C ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hx : 12 * stepFactor θ s c c.C (reserve θ c 22) ≤ M :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h₁ : max 21172 (2+96*(d:ℝ)) ≤ (c.enlarge M).C :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₁
  apply transfer_of_levels he he' (c := c.enlarge M) (d := d) (by omega) h₁ h₂
  intro n
  obtain ⟨R,hR,hX⟩ := hc n
  have hl : n ≤ R := (Nat.le_succ _).trans
    ((Nat.le_self_pow (by decide : 200 ≠ 0) _).trans hR)
  refine ⟨R,hl,?_⟩
  intro X b hstat hbound htests
  obtain ⟨Λ,hΛ,hω⟩ := hX X b hstat hbound htests
  refine ⟨Λ,hΛ,?_⟩
  intro ω hw
  exact (hω ω hw).estimates hR hk hcut (hs c) hx
    (hsep (c.enlarge M) hN (hM.trans (le_max_right _ _)) _ _ (hbound ω hw) _)

#print axioms Window.box
#print axioms Earlier.estimates
#print axioms Previous.transfer
end MaskInduction
