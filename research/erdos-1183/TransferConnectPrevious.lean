import TransferConnectRemoval
import TransferConnectModerate
import MaskInductionEnd
import LongProgressionEarlier

/-!
# Assembling the finite transfer estimate

Every lower cutoff and cost coefficient is chosen before the ambient
word length. Only the terminal scale, pilot box and finite set of tests
grow with that length. The long, moderate and removal estimates use a
single translated weight on a common finite band. All pointwise
estimates apply to every profile in the prescribed range.
-/

set_option autoImplicit false
open Finset Filter PilotTransfer MaskInduction
open CarrierCount (dyadic pairLength)
open scoped Classical
noncomputable section

namespace TransferConnect

theorem Setup.small {θ : Params} {c : ℝ} {d j₀ m : ℕ} (h : Setup θ c d j₀ m) :
    LongProgression.SmallMasks θ m := by
  intro j hj s hs
  simpa only [dyadic,Nat.cast_pow,Nat.cast_ofNat] using
    h.eligible j hj s (by simpa only [dyadic,Nat.cast_pow,Nat.cast_ofNat] using hs)

/-- The pointwise pair estimates are needed only at the fixed local
parameters. The pilot law, finite band and domain may vary. -/
def PairBounds : Prop :=
  ∀ (S : DefectSystem) (Λ : Finset ℕ) (P : Profile) (m M : ℕ),
    PairEstimate S Λ localConstant widthExponent P m M

theorem first_scale (θ : Params) : ∃ j₀ : ℕ, θ.c0 ≤ (2:ℝ)^j₀ := by
  obtain ⟨j,hj⟩ := exists_nat_gt θ.c0
  refine ⟨j,hj.le.trans ?_⟩
  exact_mod_cast (show j ≤ 2^j from Nat.lt_two_pow_self.le)

/-- Uniform cutoffs and the three estimates consumed by the mask induction. -/
theorem previous {ε α : ℝ} (he : 0 < ε) (he' : ε < epsilonCut) (ha : exponentCut < α)
    (θ : Params) (hs : ∃ j, Scales θ localConstant j) (hlocal : PairBounds)
    (h : Successful θ) : Previous ε α θ := by
  have hε := he'.le.trans epsilonCut_le
  refine ⟨he,hε,?_⟩
  intro d N _ _
  obtain ⟨j₀,hj₀⟩ := first_scale θ
  obtain ⟨j,hj⟩ := hs
  obtain ⟨m,hm⟩ := setup_exists hj d j₀
  obtain ⟨K,hN,hK,hmod⟩ := ((eventually_ge_atTop N).and
    ((LongProgression.ready θ).and (uniform_moderate h j₀))).exists
  obtain ⟨d₀,hd,C,hC,hmid⟩ := ((eventually_ge_atTop (2^m)).and hmod).exists
  let value := LongProgression.cost (coefficient θ j₀) C
  let s : Scale := ⟨K,lt_of_lt_of_le (by decide : 0 < 2) hK.large,0,
    max 1 (max (allowance m) value),le_max_left _ _⟩
  have hallow : allowance m ≤ s.C := (le_max_left _ _).trans (le_max_right _ _)
  have hvalue : value ≤ s.C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨s,hN,?_⟩
  intro n
  let M := terminal ε m n
  let R := max ((n+1)^200) (pairLength M)
  have hr : (n+1)^200 ≤ R := le_max_left _ _
  have hR : pairLength M ≤ 2*R+1 :=
    (show pairLength M ≤ R from le_max_right _ _).trans (by omega)
  refine ⟨R,hr,?_⟩

  intro X b _ hX _
  let S : DefectSystem := ⟨ε,α,θ,R,b,he,hε⟩
  let Λ := S.band j₀ (2*S.R+1)
  have hp := params S he' ha
  have ht : widthExponent ≤ 0.0001 := by norm_num [widthExponent]
  have h₀ : S.Large j₀ := hj₀
  refine ⟨Λ,DefectSystem.band_large h₀ (2*S.R+1),?_⟩
  intro ω hω
  let P := X.profile ω
  have hP : SumsetModerate.InBounds S.θ P := hX ω hω
  have hterm : terminal S.ε m n ≤ M := le_rfl
  have hpair : PairEstimate S Λ localConstant widthExponent P m M := @hlocal S Λ P m M
  have hrem : Removal S Λ n d s P :=
    removal_of_pairs (s := s) (n := n) hp ht hP hm hallow hterm hR hpair
  have hmoderate : Moderate S Λ P K d₀ C (PilotRegular.orbit (pilotCost S Λ) P) :=
    hmid S rfl hp P hP
  exact LongProgression.earlier (S := S) (s := s) (n := n) (Λ := Λ) (j₀ := j₀)
    rfl hp ht hP hm.scales hm.band hR hterm hr (params_cost hp) hm.big hm.small
    hd hpair hK hmoderate hC hvalue hrem

theorem transfer_of_success (hs : ∀ θ, ∃ j, Scales θ localConstant j)
    (hlocal : PairBounds) (h : ∀ θ : Params, Successful θ) : Transfer :=
  MaskInduction.all_transfer ⟨epsilonCut,exponentCut,epsilonCut_pos,
    fun _ _ he he' ha θ => previous he he' ha θ (hs θ) hlocal (h θ)⟩

#print axioms previous
#print axioms transfer_of_success

end TransferConnect
