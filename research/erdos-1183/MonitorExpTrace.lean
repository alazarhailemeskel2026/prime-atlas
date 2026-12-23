import MonitorExpRaw

/-!
# A triggered request on a completed history

The weighted record at j uses the trace only through j and the test
stage is strictly later. The choice of eligible sites is unchanged
when the current and later table entries are erased. These facts let
one apply the late implication directly to a completed trace.
-/

set_option autoImplicit false
open Finset StageRaw PredictableSigns MonitorLists StageLaw
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {L W X V δ T : Type} [LinearOrder V] [Fintype X] {N m j i stop : ℕ}
  {key : LabelPrefix.Keys L V N} {F : LabelPrefix.Family key W X}
  {G : LabelPrefix.Group F} {p : ℝ → V → δ} {B c C E : ℝ}

omit [LinearOrder V] in
private theorem same_input {r t : Input p C m i j G}
    (hb : r.B = t.B) (hy : r.Y = t.Y) (hd : r.D = t.D) (he : r.eligible = t.eligible) :
    r = t := by
  cases r
  cases t
  dsimp only at hb hy hd he
  subst_vars
  rfl

theorem transfer {f g : ℕ → V → ℝ} {e : V → Prop} {x : Config V}
    (h : Ready G f B p C m i j) (hg : ∀ k v, 0 < g k v)
    (hp : ∀ k < i, f k = g k) (hx : ((prepare h e).packet E).Pass x) :
    ∃ r : Ready G g B p C m i j, ((prepare r e).packet E).Pass x := by
  have hj : j < i :=
    (h.pivot.trans_lt (late_stage_bounds h.cutoff).1).trans_eq h.stage
  have hy : (G.Y f : F.Record j → ℝ) = G.Y g := by
    funext a
    unfold LabelPrefix.Group.Y LabelPrefix.Group.product
    apply congrArg (· * (2:ℝ) ^ (-F.D a))
    exact prod_congr rfl fun k hk => by rw [hp k ((Nat.le_of_lt_succ (mem_range.mp hk)).trans_lt hj)]
  have hh : Ready G g B p C m i j := by
    refine ⟨h.cutoff,h.cap,h.pivot,h.stage,h.volume,h.short,h.located,hg,?_⟩
    intro v
    rw [← hy]
    exact h.total v
  have he : prepare h e = prepare hh e := same_input rfl hy rfl rfl
  rw [he] at hx
  exact ⟨hh,hx⟩

theorem of_raw_trace (jobs : ℕ → Finset (Need V))
    {s : Bool} {P : Frame V T} {A : Tables V T} {w : History ℕ V}
    {U : Finset (Finset V)}
    (h : raw jobs m (P.trace N (P.past A i) (before P.base i w))
      (P.available N (P.past A i) i (before P.base i w)) U)
    (ha : Need.records G p C E B c s m j stop ∈ jobs m)
    (hb : ∀ Q ∈ U, Balanced Q (w i)) (hi : lateStage m = i) :
    ∃ r : Ready G (Demand.factors c s (P.trace N A w)) B p C m i j,
      ((prepare r (P.available N A i (before P.base i w))).packet E).Pass (w i) := by
  have he : P.available N (P.past A i) i (before P.base i w) =
      P.available N A i (before P.base i w) :=
    funext fun v => propext <| P.past_available N A i _ v
  rw [he] at h
  have hc : -1 < c ∧ c < 1 := (h (w i) hb _ ha).1
  obtain ⟨r,hr⟩ := of_raw jobs h ha hb hi
  refine transfer r (fun _ _ => (factor_bounds hc s _).1) ?_ hr
  intro k hk
  funext v
  rw [Demand.factors,Demand.factors,P.trace_before N A w hk]

#print axioms transfer
#print axioms of_raw_trace
end MonitorExp.Late