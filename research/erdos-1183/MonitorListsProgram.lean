import MonitorListsDemand
import MonitorListsInvariant
import MonitorExpLate

/-!
# All monitor families in one stage program

A scale carries its normalized record requests, segment rows and late
balance tests. At each stage choose all three from one observed trace.
Deferral at an earlier stage is reflected in the available-site predicate
for the current stage.
-/

set_option autoImplicit false
open Finset StageLaw MonitorMerge MonitorExp
open scoped Classical
noncomputable section

namespace MonitorLists

variable {V δ : Type} [LinearOrder V] {p : ℝ → V → δ}
    {C E : ℝ} {M J i j m : ℕ}

structure StagePlan (p : ℝ → V → δ) (C E : ℝ) (M J : ℕ) where
  scales : Finset ℕ
  lower : ∀ m ∈ scales, M ≤ m
  upper : ∀ m ∈ scales, m < 2^J
  big : 1 ≤ C
  room : ∀ m ∈ scales, Bounds C m
  requests : ∀ m, Requests p m C
  segment : ℕ → ℕ → (V → Prop) → Finset (Test V) → Prop
  raw : ℕ → Trace V → (V → Prop) → Finset (Finset V) → Prop
  light : ∀ m ∈ scales, ∀ i : ℕ, 2^i ≤ m → ∀ e,
    ∃ (α : Type) (F : LightFamily α V), F.Bounds p m C ∧ segment i m e (F.light i m)
  late : ∀ m ∈ scales, ∀ (u : Trace V) (e : V → Prop),
    (∀ j < StageRaw.lateStage m, (requests m).holds j u) →
    ∃ S : Late.Slice p C E m, raw m u e S.tests

namespace StagePlan

variable (A : StagePlan p C E M J)

def holds (i : ℕ) (u : Trace V) := ∀ m ∈ A.scales, (A.requests m).holds i u

def current (i : ℕ) := A.scales.filter fun m => 2^i ≤ m

def atLate (i : ℕ) := A.scales.filter fun m => StageRaw.lateStage m = i

theorem rows (i : ℕ) (u : Trace V) (e : V → Prop) (prev : ∀ j < i, A.holds j u) :
    ∃ R : Rows p i M (4*C),
      (∀ m ∈ R.scales, m < 2^J) ∧
      (∀ m ∈ A.current i, A.segment i m e (R.data m).light) ∧
      ∀ z, (∀ m k, PassAll ((R.data m).tests k) z) →
        ∀ w, StageLaw.Append u i e z w → A.holds i w := by
  have step (m : ℕ) (hm : m ∈ A.current i) :
      ∃ R : RowSlice p i m (4*C), A.segment i m e R.light ∧
        ∀ z, PassAll R.ordinary z → PassAll R.sheets z → ∀ w,
          StageLaw.Append u i e z w → (A.requests m).holds i w := by
    obtain ⟨hm,hi⟩ := mem_filter.mp hm
    obtain ⟨α,F,hF,hf⟩ := A.light m hm i hi e
    obtain ⟨R,hr,h⟩ := (A.requests m).choose_slice A.big (A.room _ hm)
      F hF u e (fun j hj => prev j hj m hm)
    exact ⟨R,hr.symm ▸ hf,h⟩
  choose T ht hok using step
  let R : Rows p i M (4*C) := {
    scales := A.current i
    lower := fun m hm => max_le (mem_filter.mp hm).2 (A.lower m (mem_filter.mp hm).1)
    atScale := T }
  refine ⟨R,fun m hm => A.upper m (mem_filter.mp hm).1,?_,?_⟩
  · intro m hm
    rw [R.data_eq hm]
    exact ht m hm
  intro z hz w hw m hm
  by_cases hi : 2^i ≤ m
  · have h : m ∈ A.current i := mem_filter.mpr ⟨hm,hi⟩
    have ho := hz m .ordinary
    have hs := hz m .sheet
    rw [R.data_eq h] at ho hs
    exact hok m h z ho hs w hw
  · exact (A.requests m).empty (lt_of_not_ge hi) w

theorem tests (i : ℕ) (u : Trace V) (e : V → Prop) (prev : ∀ j < i, A.holds j u) :
    ∃ S : ∀ m, Late.Slice p C E m, ∀ m ∈ A.atLate i, A.raw m u e (S m).tests := by
  have h (m : ℕ) : ∃ T : Late.Slice p C E m, m ∈ A.atLate i → A.raw m u e T.tests := by
    by_cases hm : m ∈ A.atLate i
    · obtain ⟨hh,hi⟩ := mem_filter.mp hm
      obtain ⟨T,ht⟩ := A.late m hh u e (fun j hj => prev j (hj.trans_eq hi) m hh)
      exact ⟨T,fun _ => ht⟩
    exact ⟨Late.emptySlice p C E m,fun h => (hm h).elim⟩
  choose S hs using h
  exact ⟨S,hs⟩

end StagePlan

namespace StagePlan
variable {α : Type} [Fintype V] {P : ℕ → V → α} {R : LabelTree.Realization P}
  (F : Outline V) (N : ℕ) (A : StagePlan R.p C E M F.last)

/-- The test tied to each concrete block. Its late tests are given
as scale and site-set pairs, with no auxiliary coordinates. -/
def extra : Outline.Recipe R (ℕ × Finset V) (4*C) M := fun i u T t =>
  let D := F.frame R (ℕ × Finset V) (4*C) M
  let e := D.available N T i u
  let w := D.trace N T u
  (∀ m ∈ A.current i, A.segment i m e (t.rows.data m).light) ∧
  ∃ S : ∀ m, Late.Slice R.p C E m,
    t.tests = Late.collect (A.atLate i) S ∧
    t.sites = Prod.snd ∧
    ∀ m ∈ A.atLate i, A.raw m w e (S m).tests

abbrev recipe : Outline.Recipe R (ℕ × Finset V) (4*C) M :=
  F.Invariant N A.holds (extra F N A)

theorem build : F.Build (Late.K C) E (recipe F N A) := by
  apply Outline.build_of_step
  intro i _ u T prev
  let D := F.frame R (ℕ × Finset V) (4*C) M
  obtain ⟨rows,hup,hseg,hrows⟩ := A.rows i (D.trace N T u) (D.available N T i u) prev
  obtain ⟨S,hS⟩ := A.tests i (D.trace N T u) (D.available N T i u) prev
  have hlate : ∀ m ∈ A.atLate i, M ≤ m ∧ StageRaw.lateStage m = i :=
    fun m hm => ⟨A.lower m (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  let t : Block R (ℕ × Finset V) (4*C) M i :=
    ⟨rows, Late.collect (A.atLate i) S, Prod.snd, Prod.fst⟩
  exact ⟨t,⟨Late.tests _ S hlate,Late.blocks _ S,hup⟩,
    ⟨hseg,S,rfl,rfl,hS⟩,hrows⟩

theorem assemble :
    ∃ T, F.Built (Late.K C) E (recipe F N A) T :=
  (build F N A).assemble

#print axioms rows
#print axioms build
#print axioms assemble
end StagePlan
end MonitorLists
