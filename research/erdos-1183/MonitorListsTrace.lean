import StageLawSchedule
import MonitorListsStage

/-!
# Reading one trace on the set of sites

A site is eligible if any of its occurrences is eligible. Under the
prefix condition this is equivalent to the eligibility of every occurrence.
Truncating both raw history and the table of rules does not change any
earlier output. The resulting identity is used to continue the score
invariant one stage at a time.
-/

set_option autoImplicit false
open Finset MonitorLists
open scoped Classical
noncomputable section
namespace StageLaw

abbrev Trace (V : Type) := ℕ → V → Option Bool

namespace Frame

variable {V T : Type} (F : Frame V T) (N : ℕ) (A : Tables V T)
  {i j n : ℕ} {w : History ℕ V}

/-- Equality at a stage fixes the first visit and all earlier labels. -/
structure Coherent (N : ℕ) : Prop where
  first : ∀ j, ∀ n < N, ∀ m < N, F.index j n = F.index j m → F.first n = F.first m
  earlier : ∀ j, ∀ n < N, ∀ m < N, F.index j n = F.index j m →
    ∀ i ≤ j, F.index i n = F.index i m

def available (j : ℕ) (u : History ℕ V) (v : V) : Prop :=
  ∃ n < N, F.index j n = v ∧ (F.fill A).eligible j u n

def trace (w : History ℕ V) : Trace V := fun j v =>
  if F.available N A j (before F.base j w) v then
    sample ((F.fill A).decision j (before F.base j w)) (w j) v
  else none

theorem available_iff (hc : F.Coherent N) (j : ℕ) (u : History ℕ V) (hn : n < N) :
    F.available N A j u (F.index j n) ↔ (F.fill A).eligible j u n := by
  constructor
  · rintro ⟨m,hm,he,ha⟩
    exact ((F.fill A).same u (hc.first j m hm n hn he) (hc.earlier j m hm n hn he)).mp ha
  exact fun h => ⟨n,hn,rfl,h⟩

theorem trace_read (hc : F.Coherent N) (w : History ℕ V) (j : ℕ) (hn : n < N) :
    F.trace N A w j (F.index j n) = (F.fill A).program.read j n w := by
  rw [trace,F.available_iff N A hc j _ hn]
  dsimp only [Signing.read, Signing.locked, Schedule.program, sample, fill]
  split_ifs <;> first | rfl | tauto

theorem past_available (j : ℕ) (u : History ℕ V) (v : V) :
    F.available N (F.past A j) j u v ↔ F.available N A j u v := by
  simp only [available, F.past_eligible]

theorem trace_before (w : History ℕ V) (hi : i < j) :
    F.trace N (F.past A j) (before F.base j w) i = F.trace N A w i := by
  funext v
  have hv : ∀ n, (F.fill (F.past A j)).eligible i (before F.base i w) n ↔
      (F.fill A).eligible i (before F.base i w) n :=
    fun n => F.same_eligible (F.past A j) (B := A)
      (fun _ hk => F.past_eq A (hk.trans hi)) _ n
  have hq : (F.fill (F.past A j)).decision i = (F.fill A).decision i := by
    dsimp only [fill]
    rw [F.past_eq A hi]
  simp only [trace,available,before_before _ _ hi.le,before_lt _ _ hi,hv,hq]
  split_ifs <;> rfl

end Frame

/-- The current outputs are read only at eligible sites. Earlier entries
stay fixed. The rest of the output trace is unrestricted. -/
structure Append {V : Type} (u : Trace V) (i : ℕ) (eligible : V → Prop)
    (z : V → Option Bool) (w : Trace V) : Prop where
  prior : ∀ j < i, w j = u j
  now : ∀ v, w i v = if eligible v then z v else none

namespace Frame
variable {V T : Type} (F : Frame V T) (N : ℕ) (A : Tables V T)

theorem trace_append (w : History ℕ V) (i : ℕ) :
    Append (F.trace N (F.past A i) (before F.base i w)) i
      (F.available N (F.past A i) i (before F.base i w))
      (sample ((F.fill A).decision i (before F.base i w)) (w i)) (F.trace N A w) := by
  refine ⟨fun j hj => (F.trace_before N A w hj).symm,?_⟩
  intro v
  simp only [trace,F.past_available]

#print axioms trace_append
#print axioms trace_read
end Frame
end StageLaw
