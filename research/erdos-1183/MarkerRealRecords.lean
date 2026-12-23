import MarkerRealModes
import LocalDeletionSection
import ForcedWordScales

/-!
# Ordered words, internal segments and their marker projections

A run consists of an original progression and a candidate slice. The
full record remembers all letters and the entire early class. The slice
record remembers only the original length, offset, slice length and
internal word at a given scale. Equal records have a common representative
regardless of how many progressions realize them. Marker lines need
only the unordered images, but their indices retain the ordered data.
-/

set_option autoImplicit false
open Finset LocalDeletion.Marker LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace MarkerReal

variable {L : Type}

/-- A progression with positions in a candidate slice. -/
structure Run where
  m : ℕ
  x : ℕ
  d : ℕ
  k : ℕ
  off : ℕ
  len : ℕ
  deriving DecidableEq

namespace Run

def pos (a : Run) (r : ℕ) := a.x + r*a.d

def start (a : Run) := a.pos a.off

theorem pos_shift (a : Run) (r : ℕ) : a.start + r*a.d = a.pos (a.off+r) := by
  unfold start pos
  ring

structure Valid (a : Run) (c : ForcedWord.Config) (N M : ℕ) : Prop where
  large : M ≤ a.m
  length : 2 ≤ a.k
  main : c.Main a.m a.k
  step : ForcedWord.AtScale a.m a.d
  fits : ∀ z < a.k, a.pos z < N
  ordinary : c.ordinary a.m a.x a.d a.k

theorem Valid.short {a : Run} {c : ForcedWord.Config} {N M : ℕ}
    (h : a.Valid c N M) : a.k ≤ a.m := by
  apply (Nat.cast_le (α:=ℝ)).mp
  linarith only [h.main.2,mul_le_mul_of_nonneg_right c.α_le (Nat.cast_nonneg a.m)]

theorem Valid.span {a : Run} {c : ForcedWord.Config} {N M : ℕ}
    (h : a.Valid c N M) : ((a.k:ℝ)-1)*a.d < (2:ℝ)^c.U a.m := by
  have ht : (a.k:ℝ)*a.d ≤ (2:ℝ)^c.U a.m := by
    have h₂ : a.k*a.d ≤ 2*a.k*a.d := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h₂.trans (c.span h.step (c.main_le_h h.main))
  have hp : 0 < (a.d:ℝ) := by exact_mod_cast h.step.step_pos
  linarith only [hp,ht]

end Run

structure Stamp (L : Type) where
  scale : ℕ
  original : ℕ
  off : ℕ
  len : ℕ
  letter : ℕ → L
  code : Code

def Stamp.segment (w : Stamp L) : Segment L :=
  { scale := w.scale, original := w.original, I := Fin w.len,
    letter := fun i => w.letter i.val }

def Stamp.sites [DecidableEq L] (w : Stamp L) := (range w.len).image w.letter

def Coincides (f : ℕ → L) (k : ℕ) : Prop := ∃ i j : ℕ, i < j ∧ j < k ∧ f i = f j

theorem distinct_of_not_coincides {f : ℕ → L} {k : ℕ} (h : ¬Coincides f k) :
    Set.InjOn f (↑(range k) : Set ℕ) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (h ⟨i,j,h',mem_range.mp hj,he⟩).elim
  · exact h'
  · exact (h ⟨j,i,h',mem_range.mp hi,he.symm⟩).elim

/-- All scales of a particular finite experiment. No regularity of the
alphabet away from realized positions will be needed. -/
structure Experiment (L : Type) where
  c : ForcedWord.Config
  N : ℕ
  M : ℕ
  ratio : ℝ
  slow : ℕ → L
  upper : ℝ → L → Set L
  early : ℕ → Finset ℕ
  classes : ℕ → ℕ → ℕ → ℕ → Code
  runs : Finset Run

namespace Experiment

variable [DecidableEq L] (E : Experiment L)

def classOf (a : Run) := E.classes a.m a.k a.x a.d

def full (a : Run) : Stamp L :=
  ⟨a.m,a.k,0,a.k,(fun z => E.slow (a.pos (if z < a.k then z else 0))),E.classOf a⟩

def cut (a : Run) : Stamp L :=
  ⟨a.m,a.k,a.off,a.len,(fun z => E.slow (a.pos (a.off + if z < a.len then z else 0))),
    (fun _ => none)⟩

def same (a : Run) (u : ℝ) :=
  Coincides (fun z => E.upper u (E.slow (a.pos z))) a.k

def repeated (a : Run) := E.same a (segment a.m)

def words := E.runs.filter fun a => a.Valid E.c E.N E.M ∧ ¬ E.repeated a

structure Side (a : Run) : Prop where
  valid : a.Valid E.c E.N E.M
  duplicated : E.repeated a
  inside : a.off+a.len ≤ a.k
  long : a.k ≤ 2*a.len
  internal : E.c.internal a.m a.start a.d a.len
  many : a.len ≤ 2*(E.cut a).segment.keep.card

def sides := E.runs.filter E.Side

abbrev X := ↥E.words
abbrev Y := ↥E.sides

abbrev W := ↥(E.words.image E.full)
abbrev D := ↥(E.sides.image E.cut)
abbrev H := ↥(E.words.image E.classOf)

def base (a : E.X) : E.W := ⟨_,mem_image_of_mem E.full a.property⟩
def sub (a : E.Y) : E.D := ⟨_,mem_image_of_mem E.cut a.property⟩

omit [DecidableEq L] in
theorem get_full (w : E.W) : ∃ a : E.X, E.base a = w := by
  obtain ⟨a,h,h'⟩ := mem_image.mp w.property
  exact ⟨⟨a,h⟩,Subtype.ext h'⟩

theorem get_cut (w : E.D) : ∃ a : E.Y, E.sub a = w := by
  obtain ⟨a,h,h'⟩ := mem_image.mp w.property
  exact ⟨⟨a,h⟩,Subtype.ext h'⟩

omit [DecidableEq L] in
theorem word_ok (a : E.X) : a.val.Valid E.c E.N E.M ∧ ¬ E.repeated a.val :=
  (mem_filter.mp a.property).2

theorem side_ok (a : E.Y) : E.Side a.val := (mem_filter.mp a.property).2

def matrix (w : E.W) : E.H :=
  ⟨w.val.code,by
    obtain ⟨a,rfl⟩ := E.get_full w
    exact mem_image_of_mem E.classOf a.property⟩

def repeatedAt (w : E.W) (u : ℝ) :=
  Coincides (fun z => E.upper u (w.val.letter z)) w.val.len

def exceptional (w : E.W) := E.repeatedAt w (w.val.scale / E.ratio)

omit [DecidableEq L] in
theorem at_full (a : E.X) {z : ℕ} (hz : z < a.val.k) :
    (E.base a).val.letter z = E.slow (a.val.pos z) := by
  simp only [base,full,if_pos hz]

theorem at_cut (a : E.Y) {z : ℕ} (hz : z < a.val.len) :
    (E.sub a).val.letter z = E.slow (a.val.pos (a.val.off+z)) := by
  simp only [sub,cut,if_pos hz]

omit [DecidableEq L] in
theorem repeatedAt_base (a : E.X) (u : ℝ) :
    E.repeatedAt (E.base a) u ↔ E.same a.val u := by
  constructor
  · rintro ⟨i,j,hij,hj,he⟩
    change j < a.val.k at hj
    dsimp only at he
    rw [E.at_full a (hij.trans hj),E.at_full a hj] at he
    exact ⟨i,j,hij,hj,he⟩
  · rintro ⟨i,j,hij,hj,he⟩
    refine ⟨i,j,hij,hj,?_⟩
    dsimp only at he ⊢
    rwa [E.at_full a (hij.trans hj),E.at_full a hj]

omit [DecidableEq L] in
theorem distinct (w : E.W) :
    Set.InjOn w.val.letter (↑(range w.val.len) : Set ℕ) := by
  apply distinct_of_not_coincides
  obtain ⟨a,rfl⟩ := E.get_full w
  rintro ⟨i,j,hij,hj,he⟩
  apply (E.word_ok a).2
  apply (E.repeatedAt_base a (segment a.val.m)).mp
  exact ⟨i,j,hij,hj,congrArg _ he⟩

theorem size (w : E.W) : w.val.sites.card = w.val.len := by
  rw [Stamp.sites,card_image_of_injOn (E.distinct w),card_range]

def omitted (m k : ℕ) (f : Code) :=
  (range k).filter fun z => ∃ j ∈ E.early m, f j = some (some z)

omit [DecidableEq L] in
theorem omitted_card (m k : ℕ) (f : Code) : (E.omitted m k f).card ≤ (E.early m).card := by
  let g (j : ℕ) := ((f j).getD none).getD 0
  apply (card_le_card (t:=(E.early m).image g) ?_).trans card_image_le
  intro z hz
  obtain ⟨j,hj,he⟩ := (mem_filter.mp hz).2
  exact mem_image.mpr ⟨j,hj,by simp [g,he]⟩

def word (w : E.W) : Word L E.H where
  line := ⟨w.val.sites,w.val.scale⟩
  regular := ¬ E.exceptional w
  matrix := E.matrix w
  omitted := (E.omitted w.val.scale w.val.len w.val.code).image w.val.letter

def piece (r : E.D) := r.val.segment

def position (r : E.D) : ↥(E.piece r).keep ↪ ℕ :=
  ⟨fun i => i.val.val,fun _ _ h => Subtype.ext (Fin.ext h)⟩

#print axioms distinct
#print axioms omitted_card

end Experiment
end MarkerReal
end