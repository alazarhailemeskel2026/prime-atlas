import IncidenceCubic
import RealizedLabelsGeometry
import IncidenceCodes
import WindowMomentFixed

/-!
# The schedule on actual finite letters

All sites are read from the common interval, with one prefix
projection at each stage. The prices and the omitted indices are
computed from the very same fourth-power sample as the observations.
Regularity and supply are predicates on starts, to be furnished by
the repetition test and the marker assignment respectively.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace Incidence
open GeoLabel RealizedLabels Erdos1183.CubicLabel Erdos1183.CubicLabel.Supply

variable {σ γ : Type} [Fintype σ]
variable (S : GeoLabel.Schedule) (T : Table σ γ) (F : Aux (Slow S T))
    (N x₀ m d k : ℕ) (p : ForcedWord.Config)
    (ρ : ℝ) (hp : 0 < ρ) (regular supply : Fin d → Prop)

def canonical :
    WindowMoment.Schedule
      (Set (Sites N (enlarged S T F)))
      (Set (Sites N (slow S T)) ⊕ StageSites N (slow S T)) d k :=
  WindowMoment.Schedule.fixed m (p.Main m k) regular
    (fun x i => cl S T F m (site N (enlarged S T F) (position x₀ x i)))
    (fun j x i => potential (slow S T) modulus (fun l => mesh (modulus l))
      (upper (N:=N) S T (lowCut m)) (stageCut m) j (position x₀ x i))
    ρ hp (fun x => MarkerReal.B T p m (classAt T p m k x₀ x))
    (fun x => omittedAt T p m k (classAt T p m k x₀ x))
    supply (extension d)


theorem canonical_scales : (canonical S T F N x₀ m d k p ρ hp regular supply).Scales m (extension d) :=
  by unfold canonical; apply WindowMoment.Schedule.fixed_scales

theorem canonical_uses : Uses (canonical S T F N x₀ m d k p ρ hp regular supply) T p m x₀ :=
  ⟨fun _ _ => rfl, fun _ _ _ => Subset.rfl⟩

theorem canonical_omits (x : Fin d) (i : Fin k) :
    i ∈ (canonical S T F N x₀ m d k p ρ hp regular supply).omitted x ↔
      ∃ j ∈ T.early (p.U m), classAt T p m k x₀ x j = some (some i.val) :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- Application to the raw regularity test on slow letters at m/L. -/
theorem canonical_matches {L : ℝ} (hm : 1 ≤ m)
    (hfit : x₀ + PilotTransfer.windowSpan d k ≤ N)
    (hhigh : threshold m ≤ (m:ℝ)/L)
    (hr : ∀ x, regular x → Function.Injective (fun i : Fin k =>
      RealizedLabels.high S T ((m:ℝ)/L) (position x₀ x i))) :
    Matches S T F modulus (fun j => mesh (modulus j)) N x₀ m L (canonical S T F N x₀ m d k p ρ hp regular supply) where
  fit := hfit
  low := low_visible hm hhigh
  high := hhigh
  regular x hx := (regular_iff S T hfit x).mpr (hr x hx)
  sentinel _ _ _ _ := Iff.rfl
  potential_eq _ _ _ _ _ := Iff.rfl

#print axioms canonical_scales
#print axioms canonical_uses
#print axioms canonical_omits
#print axioms canonical_matches

end Incidence
