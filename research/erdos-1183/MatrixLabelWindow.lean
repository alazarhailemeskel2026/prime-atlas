import MatrixLabelScales
import MatrixLabelMark
import MatrixProbExperiment

/-!
# Matrix observations in a fixed window

The two frequency assertions use the same finite draw and are uniform over
weighted subfamilies of starts. The total weight in every individual fiber
is at most 1/d. Only the fourth powers through m are required in the
hypotheses, though the bit counts include all retained fourth powers
through the common cutoff. The larger indices cost part of the explicit
error.
-/

set_option autoImplicit false

universe u v
namespace MatrixLabel
open Finset
open scoped Classical
noncomputable section

variable {σ : Type u} [Fintype σ] {s L N : ℕ} {c : ℝ}

namespace Schedule
variable (G : Schedule s c)

def prefixRoots (cutoff : ℕ) := Icc G.first (fourthCap cutoff)

theorem prefixRoots_iff {cutoff j : ℕ} :
    j ∈ G.prefixRoots cutoff ↔ G.first ≤ j ∧ j^4 ≤ cutoff := by
  rw [prefixRoots,mem_Icc,le_fourthCap (Nat.cast_nonneg _)]
  norm_cast

def qBits (j : ℕ) : ℝ := price s (fun j => (G.scale j).Q) j
def fBits (j : ℕ) : ℝ := price s (fun j => (G.scale j).F) j

def bitsAt (marked : ℕ → Prop) (j : ℕ) :=
  G.qBits j + if marked j then 0 else 2 * G.fBits j

def bits (cutoff : ℕ) (marked : ℕ → Prop) :=
  ∑ j ∈ G.prefixRoots cutoff, G.bitsAt marked j

def xBits (cutoff : ℕ) := ∑ j ∈ G.prefixRoots cutoff, G.qBits j

end Schedule

/-- The sample at the retained fourth power j^4 in a common experiment. -/
def atRoot (hL : 0 < L) (ω : Fin L → MatrixProb.Draw σ (Fin N))
    (n d j : ℕ) : Sample σ :=
  MatrixProb.sample Fin.val ω n d (index hL (j^4))

/-- The same sample indexed directly by the dyadic exponent. -/
def atExponent (hL : 0 < L) (ω : Fin L → MatrixProb.Draw σ (Fin N))
    (n d l : ℕ) : Sample σ :=
  MatrixProb.sample Fin.val ω n d (index hL l)

def Schedule.atLevel (G : Schedule s c) (l : ℕ) : Scale := G.scale (fourthCap l)

/-- A single x-vector at each exponent of an arbitrary subset. -/
def AtomControl (G : Schedule s c) (hL : 0 < L) (ω : Fin L → MatrixProb.Draw σ (Fin N))
    (m : ℕ) (H : Finset ℕ) (C : ℝ) : Prop :=
  ∀ (d x₀ i : ℕ), 2^(m-1) < d ∧ d ≤ 2^m →
    ∀ S ⊆ H, ∀ E : Finset (Fin d),
      (∀ a ∈ E, ∀ b ∈ E, ∀ l ∈ S,
        (atExponent hL ω (x₀+a.val) d l).x (G.atLevel l) i =
        (atExponent hL ω (x₀+b.val) d l).x (G.atLevel l) i) →
      (E.card:ℝ) ≤ 2*d*∏ l ∈ S, C/((G.atLevel l).Q:ℝ)^s

structure Window (α : Type v) (m : ℕ) where
  E : Finset α
  start : α → ℕ
  weight : α → ℝ
  left : ℕ
  d : ℕ
  step : 2^(m-1) < d ∧ d ≤ 2^m
  nonneg : ∀ a ∈ E, 0 ≤ weight a
  inside : ∀ a ∈ E, left ≤ start a ∧ start a < left+d
  atom : ∀ i, (∑ a ∈ E with start a = i, weight a) ≤ 1/(d:ℝ)

variable (G : Schedule s c) (hL : 0 < L) (ω : Fin L → MatrixProb.Draw σ (Fin N))
  (m : ℕ) (K : ℝ)

def PairControl : Prop :=
  ∀ {α : Type v} (W : Window α m) (cutoff T k : ℕ) (u : ℝ) (marked : ℕ → Prop),
    m ≤ cutoff → (cutoff : ℝ) ≤ m + (m:ℝ)^(3/4:ℝ) →
    k ≤ T → T ≤ m^2 → 1 ≤ u → u ≤ m →
    (∀ j ∈ G.prefixRoots m, ∀ a ∈ W.E,
      let M := atRoot hL ω (W.start a) W.d j
      (G.scale j).mark T k (M.x (G.scale j) 0) (M.h (G.scale j)) ≠ none ↔ marked j) →
    ∀ i i' : Fin k, i ≠ i' →
      (∀ a ∈ W.E, ∀ b ∈ W.E, ∀ j ∈ G.prefixRoots m, u ≤ ((j^4:ℕ):ℝ) →
        let A := atRoot hL ω (W.start a) W.d j
        let B := atRoot hL ω (W.start b) W.d j
        A.letter (G.scale j) i.val = B.letter (G.scale j) i.val ∧
        A.letter (G.scale j) i'.val = B.letter (G.scale j) i'.val) →

      ∀ D : ℕ, 0 < D → (D:ℝ) ≤ (2:ℝ)^((m:ℝ)/100) →
        ∀ r < D, (∑ a ∈ W.E with W.start a % D = r, W.weight a) ≤
          (2:ℝ)^(-G.bits cutoff marked + K*((m:ℝ)^(3/4:ℝ)+u)) / D

def SingleControl : Prop :=
  ∀ {α : Type v} (W : Window α m) (cutoff : ℕ) (u : ℝ),
    m ≤ cutoff → (cutoff : ℝ) ≤ m + (m:ℝ)^(3/4:ℝ) →
    1 ≤ u → u ≤ m → ∀ i : ℕ,
      (∀ a ∈ W.E, ∀ b ∈ W.E, ∀ j ∈ G.prefixRoots m, u ≤ ((j^4:ℕ):ℝ) →
        let A := atRoot hL ω (W.start a) W.d j
        let B := atRoot hL ω (W.start b) W.d j
        A.x (G.scale j) i = B.x (G.scale j) i) →
      ∀ D : ℕ, 0 < D → (D:ℝ) ≤ (2:ℝ)^((m:ℝ)/100) →
        ∀ r < D, (∑ a ∈ W.E with W.start a % D = r, W.weight a) ≤
          (2:ℝ)^(-G.xBits cutoff + K*((m:ℝ)^(3/4:ℝ)+u)) / D

#print axioms Schedule.prefixRoots_iff

end
end MatrixLabel
