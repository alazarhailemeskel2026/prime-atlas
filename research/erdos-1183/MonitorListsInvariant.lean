import MonitorListsTrace
import StageLawPlan

/-!
# Maintaining an invariant across an adaptively chosen table

A candidate block must guarantee its invariant for every admissible
current output and every compatible continuation. This makes it
possible to certify the next block using a truncated history.
The only past values used at the current stage are those at
strictly earlier stages.
-/

set_option autoImplicit false
open Finset MonitorLists MonitorMerge WindowMoment
open scoped Classical
noncomputable section
namespace StageLaw.Outline

variable {V L α : Type} [LinearOrder V] [Fintype V] {P : ℕ → V → α}
  {R : LabelTree.Realization P} {C K H : ℝ} {M j i N : ℕ}
  (F : Outline V)

/-- The two ordinary modes and the light rows are all available.
Auxiliary tests on the raw signs can be included in the extra request G. -/
def Invariant (N : ℕ) (E : ℕ → Trace V → Prop)
    (G : Recipe R L C M) : Recipe R L C M := fun i u A t =>
  G i u A t ∧
    ∀ z : V → Option Bool,
      (∀ m k, PassAll ((t.rows.data m).tests k) z) →
      ∀ w, Append ((F.frame R L C M).trace N A u) i
        ((F.frame R L C M).available N A i u) z w → E i w

variable {F} {G : Recipe R L C M} {E : ℕ → Trace V → Prop} {A : Charts R L C M}

theorem from_prefix (ha : F.Prefix K H (F.Invariant N E G) A j)
    (hi : i < j) (u : History ℕ V)
    (hu : (F.program A).Valid i (before F.base i u)) :
    E i ((F.frame R L C M).trace N A u) := by
  have h := (ha i hi _ hu).2.2
  exact h _ (F.pass A u i) _ ((F.frame R L C M).trace_append N A u i)

theorem earlier (ha : F.Prefix K H (F.Invariant N E G) A j)
    {u : History ℕ V} (hu : (F.program A).Valid j u) (hi : i < j) :
    E i ((F.frame R L C M).trace N ((F.frame R L C M).past A j) u) := by
  let T := F.frame R L C M
  have hv : (F.program A).Valid i (before F.base i u) :=
    (F.program A).toSigning.toScheme.valid_of_earlier hu.2.1
      (fun l hl hli => hu.2.2 l hl (hli.trans hi))
  have h := (ha i hi _ hv).2.2
  have ht : ∀ k < j, T.trace N (T.past A j) u k = T.trace N A u k := by
    intro k hk
    have hprev := T.trace_before N A u hk
    have hh : before T.base j u = u := hu.1
    rwa [hh] at hprev
  have app := T.trace_append N A u i
  apply h _ (F.pass A u i)
  refine ⟨fun k hk => (ht k (hk.trans hi)).trans (app.prior k hk),?_⟩
  intro v
  exact (congrFun (ht i hi) v).trans (app.now v)

/-- The local step is presented only with the observed invariants and
the stage index. All other table actions may be chosen at the step. -/
theorem build_of_step
    (h : ∀ j ≤ F.last, ∀ (u : History ℕ V) (A : Charts R L C M),
      (∀ i < j, E i ((F.frame R L C M).trace N A u)) →
      ∃ t : Block R L C M j, t.Valid K H F.last ∧ F.Invariant N E G j u A t) :
    F.Build K H (F.Invariant N E G) := by
  intro j hj A ha u hu
  exact h j hj u _ fun _ hi => earlier ha hu hi

theorem Built.final_invariant (h : F.Built K H (F.Invariant N E G) A)
    {μ : Law (History ℕ V)} {r : (F.program A).Ready}
    (hr : (F.program A).Runs r μ) {w : History ℕ V} (hw : w ∈ μ.support)
    (hi : i ≤ F.last) : E i ((F.frame R L C M).trace N A w) :=
  from_prefix h (Nat.lt_succ.mpr hi) w ((F.program A).toSigning.toScheme.valid hr hw i)

#print axioms build_of_step
#print axioms Built.final_invariant
end StageLaw.Outline
