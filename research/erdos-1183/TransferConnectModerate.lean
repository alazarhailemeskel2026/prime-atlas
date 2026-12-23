import TransferConnectBounds
import MaskInductionModerateEnd
import MaskInductionEstimates
import SumsetModerateExposure

/-!
# Uniform constants in the moderate progression estimate

For each starting index of the finite pilot band the progression
length and the bounded-step threshold may both be increased. All
constants are uniform in the law, box, color and realized profile.
The input to this reduction is the deterministic count on
the simultaneous event.
-/

set_option autoImplicit false
open Finset Filter PilotTransfer MaskInduction
open CarrierCount (MaskParameters)
open scoped Classical
noncomputable section

namespace TransferConnect

/-- The pointwise inequality on the simultaneous event in Section 7. -/
def Successful (θ : Params) : Prop :=
  ∃ K₀ D₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : DefectSystem), S.θ = θ → 1 ≤ S.A →
      ∀ (Λ : Finset ℕ) (P : Profile) (K d₀ : ℕ), K₀ ≤ K → D₀ ≤ d₀ →
        SumsetModerate.InBounds θ P →
        (∀ d : ℕ, d₀ < d → d^100 ≤ S.R → Nat.clog 2 d ∈ Λ) →
          OnSuccess S Λ P K d₀ C

def coefficient (θ : Params) (j₀ : ℕ) : ℝ := (2 : ℝ) ^ (8 * (θ.c0 + j₀ + 1))

/-- Same original reference and dyadic band for every profile. -/
def ModerateFor (θ : Params) (j₀ K d₀ : ℕ) (C : ℝ) : Prop :=
  ∀ (S : DefectSystem), S.θ = θ → MaskParameters S localConstant widthExponent →
    ∀ P : Profile, SumsetModerate.InBounds S.θ P →
      let Λ := S.band j₀ (2*S.R+1)
      Moderate S Λ P K d₀ C (PilotRegular.orbit (pilotCost S Λ) P)

theorem params_cost {S : DefectSystem} {c ν : ℝ} (h : MaskParameters S c ν) : 8 ≤ S.A := by
  linarith only [h.cost, h.cost_pos, mul_le_mul_of_nonneg_left h.c_small h.cost_pos.le]

theorem uniform_moderate {θ : Params} (h : Successful θ) (j₀ : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ d₀ : ℕ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ModerateFor θ j₀ K d₀ C := by
  obtain ⟨K₀,D₀,C,hC,hs⟩ := h
  obtain ⟨Q,N,u,_,_,hu,hi,he⟩ := SumsetModerate.exposure θ
  have hl : 0 < localConstant := by norm_num [localConstant,widthExponent]
  have hl' : localConstant ≤ 1/2 := by norm_num [localConstant,widthExponent]
  filter_upwards [eventually_ge_atTop K₀, eventually_gt_atTop 0,
    eventually_ge_atTop (2*Q), eventually_ge_atTop N] with K h₀ hK hQ hN
  filter_upwards [eventually_ge_atTop D₀, eventually_prepared θ hl hl' j₀] with d₀ hd hp
  refine ⟨shortCost d₀ (coefficient θ j₀) (max (C+12) (2*u*θ.c1)), ?_, ?_⟩
  · exact (show 0 ≤ C+12 by linarith).trans ((le_max_left _ _).trans (le_max_left _ _))
  intro S hθ hparams P hP
  subst θ
  let Λ := S.band j₀ (2*S.R+1)
  have hA : 1 ≤ S.A := le_trans (by norm_num : (1:ℝ) ≤ 8) (params_cost hparams)
  have hb : ∀ d, d₀ < d → d^100 ≤ S.R → Nat.clog 2 d ∈ Λ := by
    intro d h₁ h₂
    rw [← firstIndex_clog]
    exact hp.ready.mem h₁ h₂
  have hgood := hs S rfl hA Λ P K d₀ h₀ hd hP hb
  have hg := PilotRegular.weight_regular S Λ (Nat.cast_pos.mp (r₀_pos S.θ)) P
  exact hgood.moderate hC hK hparams le_rfl hp hP hQ hN hi he hu.le hg.dominates

#print axioms uniform_moderate

end TransferConnect
