import LongProgression
import MaskInductionEstimates

/-!
# Supplying the progression inputs of the mask induction

The pair estimates and the moderate progression estimate imply the
arbitrary-length progression estimate inside the chosen finite pilot
box. The unrestricted removal hypothesis remains an explicit input
for the separate induction on masks with no long run.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotRegular
open CarrierCount (MaskParameters pairLength)
open TransferConnect (Scales terminal PairEstimate)
open scoped Classical
noncomputable section
namespace LongProgression

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν C₀ : ℝ}
    {P : Profile} {n m M j₀ d₀ d : ℕ} {s : Scale}

theorem earlier (hΛ : Λ = S.band j₀ (2*S.R+1))
    (hp : MaskParameters S c ν) (ht : ν ≤ 0.0001)
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p)
    (hs : Scales S.θ c m) (hj : j₀ ≤ m) (hR : pairLength M ≤ 2*S.R+1)
    (hterm : terminal S.ε m n ≤ M) (hr : (n+1)^200 ≤ S.R) (hA : 8 ≤ S.A)
    (hm : 200 ≤ m) (hsmall : SmallMasks S.θ m) (hD : 2^m ≤ d₀)
    (hpair : PairEstimate S Λ c ν P m M)
    (hK : Ready S.θ s.K)
    (hmod : Moderate S Λ P s.K d₀ C₀ (orbit (pilotCost S Λ) P))
    (hpos : 0 ≤ C₀) (hc : LongProgression.cost (S.coefficient j₀) C₀ ≤ s.C)
    (hrem : Removal S Λ n d s P) :
    Earlier S Λ n d s P := by
  have h : Box S Λ c ν P n j₀ d₀ m M :=
    ⟨hΛ,hp,ht,hP,hs,hj,hR,hterm,hr,hA,hm,hsmall,hD,hpair⟩
  have hg : RegularAt (S.weight Λ) (pilotCost S Λ) (r₀ S.θ) P :=
    weight_regular S Λ (Nat.cast_pos.mp (r₀_pos S.θ)) P
  exact ⟨h.progressions hK hg hmod hpos hc,
    (hmod.enlarge ((cost_ge _ hpos).trans hc) hg.one_le).clean,hrem⟩

#print axioms earlier
end LongProgression
