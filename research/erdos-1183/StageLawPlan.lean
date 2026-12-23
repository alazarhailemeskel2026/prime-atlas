import StageLawSchedule
import LabelTreeLaw
import MonitorMergeLight

/-!
# One history-dependent block of row tables

A block consists of the row families for a given stage and all of its
late tests. Bounds on the rows and tests imply the single-stage
signing law on exactly the allowed raw configurations. The same
block gives deterministic output caps and the raw balance tests.
Requiring all row scales to lie below 2^J enforces termination by J.
-/

set_option autoImplicit false
open Finset PredictableSigns StageRaw MonitorMerge
open scoped Classical
noncomputable section

namespace StageLaw

variable {V L α : Type} [LinearOrder V] [Fintype V] {P : ℕ → V → α}
  {R : LabelTree.Realization P} {C K H : ℝ} {M j₀ j J : ℕ}

structure Block (R : LabelTree.Realization P) (L : Type) (C : ℝ) (M j : ℕ) where
  rows : Rows R.p j M C
  tests : Finset L
  sites : L → Finset V
  scale : L → ℕ

namespace Block
variable (A : Block R L C M j)

def blank (R : LabelTree.Realization P) (L : Type) (C : ℝ) (M j : ℕ) : Block R L C M j where
  rows := ⟨∅, fun m hm => (notMem_empty m hm).elim, fun m hm => (notMem_empty m hm).elim⟩
  tests := ∅
  sites _ := ∅
  scale _ := 0

def out : Output V where
  allowed := R.allowed A.rows.stage Index.m Index.sheet j A.tests A.sites
  decision := A.rows.stage.keep R.t
  scale := StageChain.cause A.rows.stage R.t Index.m

structure Valid (K H : ℝ) (J : ℕ) : Prop where
  late : LateTests j M K H A.tests A.sites A.scale
  blocks : ScaleBlocks R.p A.tests A.sites A.scale
  upper : ∀ s ∈ A.rows.scales, s < 2^J

variable {A}

theorem Valid.single (h : A.Valid K H J) (hc : LabelTree.Cutoff C K H M j₀) :
    R.Single A.rows.stage Index.m Index.sheet j M j₀ A.tests A.sites :=
  R.single hc A.rows.rowData A.rows.blocks h.late h.blocks

theorem Valid.balanced (h : A.Valid K H J) (hc : LabelTree.Cutoff C K H M j₀)
    {x : Config V} (hx : x ∈ A.out.allowed) {u : L} (hu : u ∈ A.tests) :
    StageRaw.Balanced (A.sites u) x :=
  (h.single hc).law.balanced hx hu

theorem intro_rows (A : Block R L C M j) :
    StageChain.Intro A.rows.stage R.t (R.D A.rows.stage Index.m) :=
  R.intro_scale A.rows.blocks

private theorem ends {s : ℕ} (hl : 2^j ≤ s) (hh : s < 2^J) :
    j < J ∧ ⌊(69/100:ℝ)*Real.logb 2 s⌋₊ ≤ J := by
  have hm : 1 ≤ (s:ℝ) := by exact_mod_cast (Nat.one_le_two_pow.trans hl)
  have h : Real.logb 2 (s:ℝ) ≤ J := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith),Real.rpow_natCast]
    exact_mod_cast hh.le
  have hp := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hm
  refine ⟨?_,?_⟩
  · by_contra! hj
    exact not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<2) hj).trans hl) hh
  · apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (mul_nonneg (by norm_num) hp)).trans (by linarith)

theorem Valid.standard (h : A.Valid K H J) (hc : LabelTree.Cutoff C K H M j₀) :
    Standard R.p M j₀ J j A.out := by
  have hs := h.single hc
  refine ⟨hs.law.toProductLaw,?_,?_,?_⟩
  · intro hj v
    have he : latePrice 1 j = StageChain.Powers.late (2^j) := by
      unfold latePrice StageChain.Powers.late
      norm_num [show (12/10:ℝ) = 1.2 by norm_num]
    rw [he]
    exact hs.bounds.stages hj _ (R.complete v)
  · intro v s
    have he : scalePrice s = StageChain.Powers.single s := by
      unfold scalePrice StageChain.Powers.single
      rw [show (89/100:ℝ) = 0.89 by norm_num]
    rw [he]
    exact hs.bounds.scales _ (R.complete v) s
  · intro x _ v hd
    obtain ⟨hL,i,hi,_,he⟩ := hs.witness x v hd
    refine ends ((le_max_left _ _).trans hL) ?_
    change StageChain.cause A.rows.stage R.t Index.m x v < 2^J
    rw [← he]
    exact h.upper _ (A.rows.present (A.rows.listed.mp hi))

#print axioms Valid.standard
#print axioms Valid.balanced
end Block
end StageLaw

end

/-!
# Sequential plans built from row families

The admissible data at each stage are a family of row tests and a
family of late tests. The recipe may impose other conditions on the
current block. Its step uses the earlier blocks and needs only the
trace entries accepted on the particular incoming history.

The resulting plan has a finite law, the prescribed conditional
expectations, the scale and stage bounds, and the pointwise late
tests. The same raw trace is used in every assertion.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns StageRaw MonitorMerge
open scoped Classical
noncomputable section

namespace StageLaw

structure Outline (V : Type) where
  last : ℕ
  first : ℕ → ℕ
  base : History ℕ V
  index : ℕ → ℕ → V

variable {V L α : Type} [LinearOrder V] [Fintype V] {P : ℕ → V → α}
  {R : LabelTree.Realization P} {C K H : ℝ} {M j₀ j N : ℕ}

/-- The function type permits the shape of the rows to depend on j.
Only the j-th component is inspected at stage j. -/
abbrev Book (R : LabelTree.Realization P) (L : Type) (C : ℝ) (M : ℕ) :=
  ∀ j : ℕ, Block R L C M j

namespace Outline
variable (F : Outline V)

def frame (R : LabelTree.Realization P) (L : Type) (C : ℝ) (M : ℕ) :
    Frame V (Book R L C M) where
  last := F.last
  first := F.first
  base := F.base
  index := F.index
  off := Block.blank R L C M
  view j t := (t j).out

abbrev Charts (R : LabelTree.Realization P) (L : Type) (C : ℝ) (M : ℕ) :=
  Tables V (Book R L C M)

abbrev program (A : Charts R L C M) :=
  ((F.frame R L C M).fill A).program

abbrev Recipe (R : LabelTree.Realization P) (L : Type) (C : ℝ) (M : ℕ) :=
  ∀ j : ℕ, History ℕ V → Charts R L C M → Block R L C M j → Prop

def asks (K H : ℝ) (G : Recipe R L C M)
    (j : ℕ) (u : History ℕ V) (A : Charts R L C M) (t : Book R L C M) : Prop :=
  (t j).Valid K H F.last ∧ G j u A (t j)

def Prefix (K H : ℝ) (G : Recipe R L C M) (A : Charts R L C M) (j : ℕ) : Prop :=
  (F.frame R L C M).Complete A (F.asks K H G) j

def Build (K H : ℝ) (G : Recipe R L C M) : Prop :=
  ∀ j ≤ F.last, ∀ A, F.Prefix K H G A j → ∀ u, (F.program A).Valid j u →
    ∃ t : Block R L C M j, t.Valid K H F.last ∧ G j u ((F.frame R L C M).past A j) t

variable {F} {G : Recipe R L C M} {A : Charts R L C M}

theorem Build.assemble (h : F.Build K H G) :
    ∃ A, F.Prefix K H G A (F.last + 1) := by
  refine (F.frame R L C M).choose_tables (G := F.asks K H G) ?_
  intro j hj A ha u hu
  obtain ⟨t,ht,hg⟩ := h j hj A ha u hu
  let t' : Book R L C M := Function.update (Block.blank R L C M) j t
  refine ⟨t',?_⟩
  unfold asks
  rw [show t' j = t from Function.update_self _ _ _]
  exact ⟨ht,hg⟩

def Built (F : Outline V) (K H : ℝ) (G : Recipe R L C M) (A : Charts R L C M) :=
  F.Prefix K H G A (F.last+1)

theorem Built.inputs (h : F.Built K H G A) (hj : j ∈ (F.program A).stages)
    {u : History ℕ V} (hu : (F.program A).Valid j u) :
    (A j u j).Valid K H F.last ∧ G j u ((F.frame R L C M).past A j) (A j u j) :=
  h j (mem_range.mp hj) u hu

theorem Built.standards (h : F.Built K H G A) (hc : LabelTree.Cutoff C K H M j₀) :
    (F.frame R L C M).Standards A R.p M j₀ := by
  intro i hi u hu
  exact ((h i (Nat.lt_succ.mpr hi) u hu).1).standard hc

theorem Built.experiment (h : F.Built K H G A) (hc : LabelTree.Cutoff C K H M j₀)
    (hf : ∀ n < N, F.first n ≤ F.last) :
    ∃ μ, (F.program A).Runs (h.standards hc).laws.ready μ ∧
      ∀ w ∈ μ.support, ∀ n < N, (F.program A).Route w n :=
  (h.standards hc).experiment hf

def chosen (F : Outline V) (A : Charts R L C M) (j : ℕ) (w : History ℕ V) :=
  A j (before F.base j w) j

def Admitted (F : Outline V) (A : Charts R L C M) (w : History ℕ V) :=
  (∀ j ∉ (F.program A).stages, w j = F.base j) ∧
    ∀ j ∈ (F.program A).stages, w j ∈ (F.chosen A j w).out.allowed

theorem admitted {μ : Law (History ℕ V)} {r : (F.program A).Ready}
    (h : (F.program A).Runs r μ) {w : History ℕ V} (hw : w ∈ μ.support) :
    F.Admitted A w :=
  ⟨h.idle w hw, (F.program A).toSigning.toScheme.prescribed h hw⟩

theorem Admitted.valid {w : History ℕ V} (hw : F.Admitted A w) (j : ℕ) :
    (F.program A).Valid j (before F.base j w) :=
  (F.program A).toSigning.toScheme.valid_of_earlier hw.1 (fun i hi _ => hw.2 i hi)

theorem Built.admitted_balanced (h : F.Built K H G A) (hc : LabelTree.Cutoff C K H M j₀)
    {w : History ℕ V} (hw : F.Admitted A w)
    (hj : j ∈ (F.program A).stages) {u : L} (hu : u ∈ (F.chosen A j w).tests) :
    StageRaw.Balanced ((F.chosen A j w).sites u) (w j) :=
  (h.inputs hj (hw.valid j)).1.balanced hc (hw.2 j hj) hu

theorem Built.balanced (h : F.Built K H G A) (hc : LabelTree.Cutoff C K H M j₀)
    {μ : Law (History ℕ V)} {r : (F.program A).Ready}
    (hr : (F.program A).Runs r μ) {w : History ℕ V} (hw : w ∈ μ.support)
    (hj : j ∈ (F.program A).stages) {u : L} (hu : u ∈ (F.chosen A j w).tests) :
    StageRaw.Balanced ((F.chosen A j w).sites u) (w j) :=
  h.admitted_balanced hc (admitted (F := F) (A := A) hr hw) hj hu

theorem pass (F : Outline V) (A : Charts R L C M) (w : History ℕ V) (j m : ℕ)
    (k : Kind) :
    MonitorLists.PassAll (((F.chosen A j w).rows.data m).tests k)
      (MonitorLists.sample ((F.program A).decision j (before F.base j w)) (w j)) :=
  (F.chosen A j w).rows.pass_kind (F.chosen A j w).intro_rows _ m k

#print axioms Build.assemble
#print axioms Built.standards
#print axioms Built.experiment
#print axioms Admitted.valid
#print axioms Built.admitted_balanced
#print axioms Built.balanced
#print axioms pass
end Outline
end StageLaw

end
