import MatrixLabelTest
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Catalogues of matrix tests and suffix costs

Each scale has a finite collection of tests with prescribed bounds
on the constant Fourier coefficient. The cost assumptions refer only
to products on the current scale and the larger retained scales.
-/

set_option autoImplicit false

universe u v w
namespace MatrixFreq
noncomputable section
open Finset MatrixLabel

structure Catalog (κ : Type v) where
  Choice : ℕ → Type w
  choices : ∀ l, Fintype (Choice l)
  test : ∀ l, Choice l → Test.{u,v} κ
  M : ∀ l, Choice l → ℝ
  R : ℕ → κ → ℕ
  Q : ℕ → ℕ

attribute [instance] Catalog.choices

def suffix (S : Finset ℕ) (l : ℕ) : Finset ℕ := S.filter (l ≤ ·)

namespace Catalog

variable {κ : Type v} (C : Catalog.{u,v,w} κ)

/-- A suffix product is specified by one test per retained scale. -/
abbrev Pick (S : Finset ℕ) := ∀ j : S, C.Choice j.val

def budget (S : Finset ℕ) (c : C.Pick S) : ℝ := ∏ j : S, C.M j.val (c j)
def mass (S : Finset ℕ) (c : C.Pick S) : ℝ := ∏ j : S, (C.test j.val (c j)).mass

variable [Fintype κ]

/-- Here N is a common frequency-grid denominator. The angular
frequency equals the normalized sample divided by the product of the
scale length and resolution. -/
def theta {ι : Type*} {N : ℕ} (idx : ℕ → ι) (w : ι → κ → Fin N) (l : ℕ) (i : κ) : ℝ :=
  ((w (idx l) i).val : ℝ) / N / ((2 : ℝ)^l * C.R l i)

def output {ι : Type*} {N : ℕ} (S : Finset ℕ) (c : C.Pick S)
    (idx : ℕ → ι) (w : ι → κ → Fin N) (x : ℝ) : ℂ :=
  ∏ j : S, (C.test j.val (c j)).value (fun i => x * C.theta idx w j.val i)

structure Valid (S : Finset ℕ) (m U : ℕ) : Prop where
  cap : (U : ℝ) ≤ (2:ℝ)^((m:ℝ)/100)
  below : ∀ l ∈ S, l ≤ m
  range : ∀ l ∈ S, ((m:ℝ)^(3/4:ℝ)) ≤ ((m-l:ℕ):ℝ)
  resolution : ∀ l ∈ S, ∀ i, 0 < C.R l i ∧ C.R l i ≤ C.Q l
  qpos : ∀ l ∈ S, 0 < C.Q l
  qbound : ∀ l ∈ S, (C.Q l : ℝ) ≤ (2:ℝ)^(((m-l:ℕ):ℝ)/40)
  degree : ∀ l ∈ S, ∀ a, (C.test l a).Degree (C.R l)
  mpos : ∀ l ∈ S, ∀ a, 0 < C.M l a
  mean : ∀ l ∈ S, ∀ a, ‖(C.test l a).mean‖ ≤ C.M l a
  count : ∀ l ∈ S, (∏ j ∈ suffix S l, (Fintype.card (C.Choice j) : ℝ)) ≤
    (2:ℝ)^(((m-l:ℕ):ℝ)/10)
  masses : ∀ l ∈ S, ∀ c : C.Pick (suffix S l),
    C.mass (suffix S l) c ≤ (2:ℝ)^(((m-l:ℕ):ℝ)/20)
  prices : ∀ l ∈ S, ∀ c : C.Pick (suffix S l),
    (2:ℝ)^(-((m-l:ℕ):ℝ)/3) ≤ C.budget (suffix S l) c
  high : ∀ l ∈ S, m ≤ 2*(m-l) ∨
    (U : ℝ) * (∑ j ∈ suffix S l, (Fintype.card κ:ℝ) / (2:ℝ)^j) ≤ 1/2

end Catalog
end
end MatrixFreq
