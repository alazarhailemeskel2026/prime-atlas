import MonitorExpValid
import MonitorExpCodes
import LabelPrefixActual

/-!
# The simultaneous catalogue for one realized family

All requests, for both choices of the bias and both orientations, use the
whole dyadic horizon at their scale. Each supplied tier also requests
the late test with the main bias for each possible trigger.
-/

set_option autoImplicit false
open Finset MonitorExp MonitorExp.Classes StageRaw LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace MonitorLists

variable {V δ L : Type} [DecidableEq L] (E : MarkerReal.Experiment L)
  (K : LabelPrefix.Keys L V E.N) (hK : K.slow = E.slow)
  (J : L → ℕ) (B : ℕ → E.H → ℝ) (fallback : ℕ → ℝ) (ρ : ℝ)

def catalogue : Choices (E.fullFamily K hK) E.H where
  classes := codes E
  group := LabelPrefix.block E K hK J
  base := exponent B fallback
  amplitude := fun _ a => if a then 1-2*ρ else 1/2
  stop := fun m _ => Nat.log 2 m
  active := fun _ _ _ _ => True

variable {E K hK J B fallback ρ} {p : ℝ → V → δ} {C Z : ℝ} {D : Finset ℕ}
  {m k j : ℕ} [LinearOrder V]
  (h : ∀ m ∈ D, (catalogue E K hK J B fallback ρ).Valid p C Z m)

include h in
theorem all_charges (hg : m ∈ D) (hk : k ≤ m) {t : Tier E.H}
    (ht : t ∈ tiers (codes E m)) (a b : Bool) :
    Demand.records (LabelPrefix.block E K hK J m k t) (exponent B fallback m t)
      (if a then 1-2*ρ else 1/2) b m (Nat.log 2 m) ∈ (Choices.central h m).U := by
  rw [Choices.central_ordinary h hg]
  exact (catalogue E K hK J B fallback ρ).mem_ordinary
    (a := a) (t := t) hk ht trivial b

include h in
theorem balance_charges (hg : m ∈ D) (hk : k ≤ m) {t : Tier E.H}
    (ht : t ∈ tiers (codes E m)) (b : Bool) :
    Demand.records (LabelPrefix.block E K hK J m k t) (exponent B fallback m t)
      (1/2) b m (Nat.log 2 m) ∈ (Choices.central h m).U :=
  all_charges h hg hk ht false b

theorem all_jobs (hm : 2^250 ≤ m) (hk : k ≤ m) {z : E.H}
    (hz : z ∈ codes E m) (hj : j ≤ triggerEnd m) (b : Bool) :
    Late.Need.records (LabelPrefix.block E K hK J m k (.supplied z)) p C Z
      (B m z) (1-2*ρ) b m j (Nat.log 2 m) ∈
      (catalogue E K hK J B fallback ρ).jobs p C Z m :=
  (catalogue E K hK J B fallback ρ).mem_jobs p C Z hm hk hz trivial hj b

#print axioms all_charges
#print axioms balance_charges
#print axioms all_jobs
end MonitorLists
