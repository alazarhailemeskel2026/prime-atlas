import MatrixFreqChar
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite character expansions for matrix tests

A term is an indexed coefficient and an integral frequency vector. Equal
frequencies need not be merged. In particular the mean sums all terms whose
frequency vector vanishes. The mass is the sum of absolute coefficients
before any cancellation. Coordinates can be split into arbitrary blocks.
-/

set_option autoImplicit false

universe u v
namespace MatrixLabel
open MatrixFreq
noncomputable section

structure Test (κ : Type v) where
  Term : Type u
  finite : Fintype Term
  coeff : Term → ℂ
  freq : Term → κ → ℤ

attribute [instance] Test.finite

namespace Test
variable {κ : Type v} (A : Test.{u,v} κ)

def mass : ℝ := ∑ a, ‖A.coeff a‖

theorem mass_nonneg : 0 ≤ A.mass := Finset.sum_nonneg fun _ _ => norm_nonneg _

def Degree (R : κ → ℕ) : Prop := ∀ a i, |A.freq a i| < (R i : ℤ)

variable [Fintype κ]

def value (θ : κ → ℝ) : ℂ :=
  ∑ a, A.coeff a * chi (∑ i, (A.freq a i : ℝ) * θ i)

def mean : ℂ :=
  ∑ a, if (∀ i, A.freq a i = 0) then A.coeff a else 0

end Test
end
end MatrixLabel
