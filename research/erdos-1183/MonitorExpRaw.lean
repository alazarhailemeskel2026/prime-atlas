import MonitorExpLink
import MonitorListsDemand

/-!
# Raw balance requests for the current table

A request refers to just one previously monitored charge, at a stage
strictly before the test. The implications are uniform over the new
raw draw. The set of tests is chosen from the available prefix and the
current eligibility predicate. No conditions on later trace entries
are required.
-/

set_option autoImplicit false
open Finset StageRaw PredictableSigns MonitorLists
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {V δ : Type} [LinearOrder V] {m j stop M₀ : ℕ} {C E : ℝ}
  {p : ℝ → V → δ}

structure Need (V : Type) where
  stage : ℕ
  prior : Demand V
  goal : StageLaw.Trace V → (V → Prop) → Config V → Prop

namespace Need

def Feasible (a : Need V) (p : ℝ → V → δ) (C E : ℝ) (m : ℕ) : Prop :=
  a.stage < lateStage m ∧ a.stage ≤ a.prior.last ∧
    ∀ u, a.prior.goal a.stage u → ∀ e, ∃ R : Packet p C E m,
      ∀ x, R.Pass x → a.goal u e x

variable {L W X β : Type} {N lim : ℕ} {key : LabelPrefix.Keys L V N}
  {F : LabelPrefix.Family key W X} [Fintype X]
  (G : LabelPrefix.Group F) {B c : ℝ} {cls : V → β}

/-- The returned Ready witness is indexed by the test stage, so
one can apply the trigger at any definitionally different schedule. -/
def records (p : ℝ → V → δ) (C E B c : ℝ) (s : Bool) (m j stop : ℕ) : Need V where
  stage := j
  prior := Demand.records G B c s m stop
  goal u e x := (-1 < c ∧ c < 1) ∧ ∀ i, lateStage m = i →
    ∃ h : Ready G (Demand.factors c s u) B p C m i j, ((prepare h e).packet E).Pass x

theorem feasible (hm : 2 ^ 250 ≤ m) (hC : 3080 ≤ C)
    (hj : j ≤ triggerEnd m) (hs : j ≤ stop) (hv : Volume key)
    (hg : Fixed G p (lateStage m) m C cls lim) (hc : -1 < c ∧ c < 1) (s : Bool) :
    (records G p C E B c s m j stop).Feasible p C E m := by
  refine ⟨hj.trans_lt (late_stage_bounds hm).1,hs,?_⟩
  intro u hu e
  have hpos : ∀ j v, 0 < Demand.factors c s u j v :=
    fun _ _ => (factor_bounds hc s _).1
  have h : Ready G (Demand.factors c s u) B p C m (lateStage m) j :=
    from_charged hm hC hj rfl hv hg hpos hu
  refine ⟨(prepare h e).packet E,?_⟩
  intro x hx
  refine ⟨hc,?_⟩
  intro i hi
  subst i
  exact ⟨h,hx⟩

#print axioms feasible
end Need

variable (jobs : ℕ → Finset (Need V))

def raw (m : ℕ) (u : StageLaw.Trace V) (e : V → Prop) (U : Finset (Finset V)) : Prop :=
  ∀ x : Config V, (∀ Q ∈ U, Balanced Q x) → ∀ a ∈ jobs m, a.goal u e x

theorem supply (D : Requests p m C)
    (hC : 0 ≤ C) (ht : LateThreshold (K C) E M₀) (hm : M₀ ≤ m)
    (ha : ((jobs m).card:ℝ) ≤ classCount C m)
    (h : ∀ a ∈ jobs m, a.prior ∈ D.U ∧ a.Feasible p C E m)
    (u : StageLaw.Trace V) (e : V → Prop)
    (hu : ∀ j < lateStage m, D.holds j u) :
    ∃ S : Slice p C E m, raw jobs m u e S.tests := by
  refine all_packets (jobs m) ha (fun a => a.goal u e) ?_ hC ht hm
  intro a ha'
  obtain ⟨ha'',hj,hs,hf⟩ := h a ha'
  exact hf u (hu _ hj _ ha'' hs) e

/-- Recover the individual packet at the specified test stage. -/
theorem of_raw {L W X : Type} {N i : ℕ} {key : LabelPrefix.Keys L V N}
    {F : LabelPrefix.Family key W X} [Fintype X]
    {G : LabelPrefix.Group F} {B c : ℝ} {s : Bool}
    {u : StageLaw.Trace V} {e : V → Prop} {U : Finset (Finset V)} {x : Config V}
    (h : raw jobs m u e U)
    (ha : Need.records G p C E B c s m j stop ∈ jobs m)
    (hb : ∀ Q ∈ U, Balanced Q x) (hi : lateStage m = i) :
    ∃ r : Ready G (Demand.factors c s u) B p C m i j, ((prepare r e).packet E).Pass x :=
  (h x hb _ ha).2 i hi

#print axioms supply
#print axioms of_raw
end MonitorExp.Late