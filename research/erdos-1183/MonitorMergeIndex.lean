import MonitorMergeSlice
import StageChainRows

/-!
# Merging independently chosen rows into a priority list

A label contains its scale, its kind and its test. These three fields
remove possible collisions between lists of tests of different kinds.
Scales can depend on the stage. Missing scales contribute empty sets.
-/

set_option autoImplicit false
open Finset MonitorLists StageRaw StageBudgets PredictableSigns StageChain
open scoped Classical
noncomputable section

namespace MonitorMerge

variable {V β : Type}

inductive Kind
  | ordinary
  | light
  | sheet
  deriving DecidableEq

def kinds : Finset Kind := {.ordinary, .light, .sheet}

theorem in_kinds (k : Kind) : k ∈ kinds := by cases k <;> simp [kinds]

structure Index (V : Type) where
  m : ℕ
  kind : Kind
  test : Test V

namespace Index

def sheet (i : Index V) := i.kind = Kind.sheet
def sep (i : Index V) := i.kind ≠ Kind.light

theorem ordinary_iff (i : Index V) : ¬i.sheet ∧ i.sep ↔ i.kind = Kind.ordinary := by
  unfold sheet sep
  cases i.kind <;> simp

theorem light_iff (i : Index V) : ¬i.sep ↔ i.kind = Kind.light := not_not

theorem mk_inj (m : ℕ) (k : Kind) : Function.Injective (@Index.mk V m k) :=
  fun _ _ h => congrArg Index.test h

end Index

variable [LinearOrder V] {p : ℝ → V → β} {j m M : ℕ} {C : ℝ}

namespace RowSlice

def empty (p : ℝ → V → β) (j m : ℕ) (C : ℝ) : RowSlice p j m C where
  ordinary := ∅
  light := ∅
  sheets := ∅
  nonempty := by simp
  block := by simp
  small := by simp
  big := by simp
  separated := by simp
  four := by simp [(Real.exp_pos _).le]
  cost := by intro v; simp only [filter_empty, sum_empty, allowance]; positivity
  adjusted := by intro v; simp only [filter_empty, sum_empty, allowance]; positivity
  lists := by intro v; simp only [filter_empty, sum_empty]; positivity

def tests (D : RowSlice p j m C) : Kind → Finset (Test V)
  | .ordinary => D.ordinary
  | .light => D.light
  | .sheet => D.sheets

theorem tests_all (D : RowSlice p j m C) (k : Kind) :
    D.tests k ⊆ D.ordinary ∪ D.sheets ∪ D.light := by
  cases k
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right
  · exact subset_union_right.trans subset_union_left

theorem tests_empty (k : Kind) : (empty p j m C).tests k = ∅ := by cases k <;> rfl

end RowSlice

/-- The finite stages may contain no active scales. -/
structure Rows (p : ℝ → V → β) (j M : ℕ) (C : ℝ) where
  scales : Finset ℕ
  lower : ∀ m ∈ scales, max (2^j) M ≤ m
  atScale : ∀ m ∈ scales, RowSlice p j m C

namespace Rows
variable (R : Rows p j M C)

def data (m : ℕ) : RowSlice p j m C :=
  if h : m ∈ R.scales then R.atScale m h else RowSlice.empty p j m C

theorem data_eq (h : m ∈ R.scales) : R.data m = R.atScale m h := dif_pos h

def indices : Finset (Index V) :=
  R.scales.biUnion fun s => kinds.biUnion fun k => ((R.data s).tests k).image (Index.mk s k)

def stage : Stage V (Index V) ℝ where
  row i := i.test.row
  «priority» := R.indices.toList

@[simp] theorem index_set : R.stage.priority.toFinset = R.indices := by
  simp [stage]

theorem present {k : Kind} {r : Test V} (h : r ∈ (R.data m).tests k) : m ∈ R.scales := by
  by_contra hn
  rw [data,dif_neg hn,RowSlice.tests_empty] at h
  exact notMem_empty _ h

theorem index_iff {i : Index V} :
    i ∈ R.indices ↔ i.test ∈ (R.data i.m).tests i.kind := by
  constructor
  · intro hi
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hi
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    exact hr
  · intro hi
    exact mem_biUnion.mpr ⟨i.m,R.present hi,mem_biUnion.mpr
      ⟨i.kind,in_kinds _,mem_image.mpr ⟨i.test,hi,rfl⟩⟩⟩

theorem listed {i : Index V} :
    i ∈ R.stage.priority ↔ i.test ∈ (R.data i.m).tests i.kind := by
  rw [← List.mem_toFinset, R.index_set, R.index_iff]

theorem lower_of_mem {i : Index V} (hi : i ∈ R.stage.priority) :
    max (2^j) M ≤ i.m :=
  R.lower _ (R.present (R.listed.mp hi))

theorem pass {k : Kind} {r : Test V} (hr : r ∈ (R.data m).tests k)
    {t : Plan V} (ht : t.sites.Pairwise (· < ·))
    (hs : r.sites ⊆ t.sites.toFinset) (x : Config V) :
    r.Pass (sample (R.stage.keep t) x) :=
  pass_of_plan R.stage ht x (i := ⟨m,k,r⟩) (R.listed.mpr hr) rfl hs

variable [Fintype V]

@[simp] theorem support (i : Index V) : supp R.stage i = i.test.sites :=
  i.test.support

theorem pass_intro {k : Kind} {r : Test V} (hr : r ∈ (R.data m).tests k)
    {t : Plan V} {D : Index V → Plan V} (ht : Intro R.stage t D)
    (x : Config V) : r.Pass (sample (R.stage.keep t) x) := by
  let i : Index V := ⟨m,k,r⟩
  have hi : i ∈ R.stage.priority := R.listed.mpr hr
  refine R.pass hr ht.sorted ?_ x
  intro v hv
  refine List.mem_toFinset.mpr (ht.site hi ?_)
  rw [R.support]
  exact hv

omit [Fintype V] in
theorem all_tests {i : Index V} (hi : i ∈ R.stage.priority) :
    i.test ∈ (R.data i.m).ordinary ∪ (R.data i.m).sheets ∪ (R.data i.m).light :=
  (R.data _).tests_all _ (R.listed.mp hi)

theorem nonempty {i : Index V} (hi : i ∈ R.stage.priority) :
    (supp R.stage i).Nonempty := by
  rw [R.support]
  exact (R.data _).nonempty _ (R.all_tests hi)

theorem blocks : ∀ i ∈ R.stage.priority.toFinset, ∀ u ∈ supp R.stage i,
    ∀ v ∈ supp R.stage i, p (2 * (i.m:ℝ) ^ (1.001:ℝ)) u = p (2 * (i.m:ℝ) ^ (1.001:ℝ)) v := by
  intro i hi
  rw [R.support]
  exact (R.data _).block _ (R.all_tests (List.mem_toFinset.mp hi))

theorem small (i : Index V) (hi : i ∈ R.stage.priority) (hn : ¬i.sheet) :
    (supp R.stage i).card ≤ i.m := by
  rw [R.support]
  refine (R.data _).small i.test ?_
  have h := R.listed.mp hi
  unfold Index.sheet at hn
  cases e : i.kind with
  | ordinary => rw [e] at h; exact mem_union_left _ h
  | light => rw [e] at h; exact mem_union_right _ h
  | sheet => exact (hn e).elim

theorem big (i : Index V) (hi : i ∈ R.stage.priority) (hs : i.sheet) :
    ((supp R.stage i).card : ℝ) ≤ C * (i.m:ℝ)^3 := by
  rw [R.support]
  have h := R.listed.mp hi
  unfold Index.sheet at hs
  rw [hs] at h
  exact (R.data _).big i.test h

theorem separated (i : Index V) (hi : i ∈ R.stage.priority) (hs : i.sep) :
    SeparatedAt p (2^j) i.m (supp R.stage i) := by
  rw [R.support]
  refine (R.data _).separated i.test ?_
  have h := R.listed.mp hi
  unfold Index.sep at hs
  cases e : i.kind with
  | ordinary => rw [e] at h; exact mem_union_left _ h
  | light => exact (hs e).elim
  | sheet => rw [e] at h; exact mem_union_right _ h

#print axioms listed
#print axioms pass_intro

end Rows
end MonitorMerge

/-!
# Four-site multiplicity in the assembled list

The count is on individual rows, taken with the ordinary and light
tags kept separate. A test that occurs at several scales is counted
exactly at the requested scale.
-/

set_option autoImplicit false
open Finset StageChain MonitorLists
open scoped Classical
noncomputable section

namespace MonitorMerge.Rows

variable {V β : Type} [LinearOrder V] [Fintype V] {p : ℝ → V → β} {j M : ℕ} {C : ℝ}
  (R : Rows p j M C)

/-- All the rows with a given ordinary tag, scale and four sites. -/
def containing (s : ℕ) (Q : Finset V) (k : Kind) : Finset (Index V) :=
  (((R.data s).tests k).filter fun r => Q ⊆ r.sites).image (Index.mk s k)

theorem mem_containing {s : ℕ} {Q : Finset V} {i : Index V} (hi : i ∈ R.stage.priority.toFinset)
    (hs : i.m = s) (hQ : Q ⊆ supp R.stage i) :
    i ∈ R.containing s Q i.kind := by
  subst s
  rw [R.support] at hQ
  exact mem_image.mpr ⟨i.test,mem_filter.mpr ⟨R.listed.mp (List.mem_toFinset.mp hi),hQ⟩,rfl⟩

theorem four (Q : Finset V) (hQ : Q.card = 4) (s : ℕ) :
    ((R.stage.priority.toFinset.filter
      (fun i => ¬i.sheet ∧ i.m = s ∧ Q ⊆ supp R.stage i)).card : ℝ) ≤
        Real.exp (C * (s:ℝ)^(0.3:ℝ)) := by
  let A := R.containing s Q Kind.ordinary
  let B := R.containing s Q Kind.light
  have hs : (R.stage.priority.toFinset.filter
      (fun i => ¬i.sheet ∧ i.m = s ∧ Q ⊆ supp R.stage i)) ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hi,hk,hm,hq⟩ := mem_filter.mp hi
    have h := R.mem_containing hi hm hq
    cases e : i.kind with
    | ordinary => rw [e] at h; exact mem_union_left _ h
    | light => rw [e] at h; exact mem_union_right _ h
    | sheet => exact (hk e).elim
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le A B)))
  rw [Nat.cast_add]
  refine le_trans ?_ ((R.data s).four Q hQ)
  exact add_le_add (Nat.cast_le.mpr card_image_le) (Nat.cast_le.mpr card_image_le)

#print axioms four

end MonitorMerge.Rows

/-!
# Charges of a merged monitor system

The priority slice at a fixed site and scale for each row kind is
an injective copy of the incident tests of that kind. In particular
the larger allowance for unrestricted rows is applied exactly once.
-/

set_option autoImplicit false
open Finset MonitorLists StageChain StageRaw
open scoped Classical
noncomputable section

namespace MonitorMerge.Rows

variable {V β : Type} [LinearOrder V] [Fintype V] {p : ℝ → V → β} {j M : ℕ} {C : ℝ}
  (R : Rows p j M C)

theorem at_kind (v : V) (s : ℕ) (k : Kind) (g : Index V → Prop) [DecidablePred g]
    (hg : ∀ i, g i ↔ i.kind = k) :
    (slice R.stage R.stage.priority.toFinset Index.m v s).filter g =
      (((R.data s).tests k).filter (fun r => v ∈ r.sites)).image (Index.mk s k) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,hg'⟩ := mem_filter.mp hi
    obtain ⟨hi,hv,hs⟩ := slice_mem.mp hi
    rw [R.support] at hv
    rw [← hs, ← (hg i).mp hg']
    exact mem_image.mpr ⟨i.test,mem_filter.mpr
      ⟨R.listed.mp (List.mem_toFinset.mp hi),hv⟩,rfl⟩
  · intro hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨hr,hv⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨slice_mem.mpr
      ⟨List.mem_toFinset.mpr (R.listed.mpr hr),?_,rfl⟩,(hg _).mpr rfl⟩
    rw [R.support]
    exact hv

theorem charge (v : V) (s : ℕ) (k : Kind) (g : Index V → Prop) [DecidablePred g]
    (hg : ∀ i, g i ↔ i.kind = k) (a : Test V → ℝ) :
    (∑ i ∈ slice R.stage R.stage.priority.toFinset Index.m v s with g i, a i.test) =
      ∑ r ∈ (R.data s).tests k with v ∈ r.sites, a r := by
  rw [R.at_kind v s k g hg,sum_image (Index.mk_inj _ _).injOn]

theorem rowData : RowData R.stage p j M Index.m Index.sheet Index.sep C where
  lower _ := R.lower_of_mem
  small := R.small
  big := R.big
  sheets i _ hs := by
    unfold Index.sep
    unfold Index.sheet at hs
    simp [hs]
  separated := R.separated
  four Q hQ s _ := R.four Q hQ s
  ordinary v s _ := by
    exact (R.charge v s Kind.ordinary (fun i => ¬i.sheet ∧ i.sep)
      Index.ordinary_iff (fun r => 1 / r.cap)).trans_le ((R.data s).cost v)
  unrestricted v s _ := by
    simp only [loss, R.support]
    exact (R.charge v s Kind.light (fun i => ¬i.sep) Index.light_iff
      (fun r => (2:ℝ) ^ (gamma j * r.sites.card) / r.cap)).trans_le ((R.data s).adjusted v)
  lists v s _ := by
    exact (R.charge v s Kind.sheet Index.sheet (fun _ => Iff.rfl)
      (fun r => 1 / r.cap)).trans_le ((R.data s).lists v)

#print axioms rowData
#print axioms blocks

end MonitorMerge.Rows