import MonitorListsCatalogue
import WindowMomentRequests

/-!
# Finding a realized regular start in the common catalogue
-/

set_option autoImplicit false
open Finset MonitorExp MonitorExp.Classes StageRaw LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace MonitorLists

variable {V δ L Λ Q : Type} [DecidableEq L] {E : MarkerReal.Experiment L}
  {K : LabelPrefix.Keys L V E.N} {hK : K.slow = E.slow}
  {J : L → ℕ} {B : ℕ → E.H → ℝ} {fallback : ℕ → ℝ} {ρ : ℝ}
  {p : ℝ → V → δ} {C Z : ℝ} {D : Finset ℕ} [LinearOrder V]
  {d k m o : ℕ} {S : WindowMoment.Schedule Λ Q d k} {a : E.X} {x : Fin d}

theorem listed (h : ∀ m ∈ D, (catalogue E K hK J B fallback ρ).Valid p C Z m)
    (hw : S.Witness o m x J E.word (E.fullFamily K hK) a B)
    (ho : ((E.word (E.base a)).omitted.card:ℝ) ≤ Z * (m:ℝ)^(0.25:ℝ))
    (hρ : S.ρ = ρ) (hk : k ≤ m) (hi : S.i₀ ≤ triggerEnd m)
    (hm : 2^250 ≤ m) (hg : m ∈ D) (b : Bool) :
    S.Listed o m x b (LabelPrefix.aligned E K hK) E.exceptional J B fallback
      (Choices.central h m) ((catalogue E K hK J B fallback ρ).jobs p C Z) Z a := by
  have hz : E.matrix (E.base a) ∈ codes E m :=
    MonitorExp.Classes.member E (w := E.base a) hw.scale
  have ht : S.tier x (E.matrix (E.base a)) ∈ tiers (codes E m) := by
    unfold WindowMoment.Schedule.tier
    split
    · exact MonitorExp.Classes.supplied hz
    · exact MonitorExp.Classes.poor hz
  refine ⟨hw,ho,?_,?_⟩
  · rw [hρ]
    exact all_charges h hg hk ht true b
  · intro _ j hj
    rw [hρ]
    exact all_jobs hm hk hz (hj.trans hi) b

#print axioms listed
end MonitorLists
