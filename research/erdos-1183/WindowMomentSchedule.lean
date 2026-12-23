import WindowMomentStarts
import WindowMomentClasses

/-!
# Data for the deterministic window expansion

One schedule is fixed for a single interval of d starts. All choices
are functions of the original labels, including the labels of starts
that contribute zero. The last-triple rule will choose its masks
from this data before any stage is sampled.

Price lists all the charges that need incidence estimates. Its argument
is the entire price of one word, including both alternatives when the
late test is used. The common upper bound H is used in the expensive
restoration charges. The actual plan pays the smaller cost given by the
number of erased sentinel occurrences.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

/-- Geometry and cutoff data. The late exponent is an absolute cap
on the prefix gain. In the application u, v and poor correspond to
savings relative to the class exponent B. -/
structure Schedule (V Q : Type) (d k : ℕ) where
  regular : Fin d → Prop
  upper : Fin d → Fin k → V
  label : ℕ → Fin d → Fin k → Q
  main : Prop
  H : ℕ
  i₀ : ℕ
  i₁ : ℕ
  test : ℕ
  ρ : ℝ
  positive : 0 < ρ
  u : ℝ
  v : ℝ
  poor : ℝ
  B : Fin d → ℝ
  late : Fin d → ℕ → ℝ
  omitted : Fin d → Finset (Fin k)
  supply : Fin d → Prop

namespace Schedule
variable {V Q : Type} {d k t : ℕ} (S : Schedule V Q d k)

/-- Sentinel multiplicity against the entire earlier list. -/
def h (p : Draw t (Fin d)) (i : Fin t) : ℕ :=
  (marks (fun r => S.upper (p r)) i).card

/-- Potential-class collisions at stage j, before eligibility. -/
def hits (p : Draw t (Fin d)) (i : Fin t) (j : ℕ) : Finset (Fin k) :=
  marks (fun r => S.label j (p r)) i

def pair (p : Draw t (Fin d)) (i : Fin t) : Prop :=
  2 ≤ S.h p i ∨ 2 ≤ (S.hits p i 0).card

/-- An upper bound for one retained term with early gain exponent a. -/
def cap (x : Fin d) (a : ℝ) : ℝ :=
  S.ρ⁻¹ ^ S.H * (2 ^ (S.omitted x).card * 2 ^ a * 4)

/-- The base and seven kinds of exceptional charges. Every exceptional
case includes regularity of the new start. -/
def Price (p : Draw t (Fin d)) (i : Fin t) (W : ℝ) : Prop :=
  W ≤ 4 * S.ρ⁻¹ ∨
  S.regular (p i) ∧ (
    (S.main ∧ S.H ≤ S.h p i ∧ W ≤ 2 ^ k) ∨
    (¬S.main ∧ S.pair p i ∧ W ≤ 2 ^ k) ∨
    (S.main ∧ 2 ≤ S.h p i ∧ W ≤ 4 * S.ρ⁻¹ ^ S.H) ∨
    (S.main ∧ 3 ≤ (S.hits p i S.i₁).card ∧ W ≤ 2 ^ k) ∨
    (S.main ∧ 3 ≤ (S.hits p i 0).card ∧ W ≤ S.cap (p i) (S.B (p i) - S.poor)) ∨
    (S.main ∧ 3 ≤ (S.hits p i 0).card ∧
      W ≤ S.cap (p i) (S.B (p i) - S.u) + S.cap (p i) (S.B (p i) - S.v / 2)) ∨
    (S.main ∧ ∃ j, S.i₀ < j ∧ j < S.i₁ ∧ 3 ≤ (S.hits p i j).card ∧
      W ≤ S.cap (p i) (S.late (p i) j)))

/-- Refinement compares labels even on starts that were discarded. -/
structure Geometry : Prop where
  upper_distinct : ∀ x, S.regular x → Function.Injective (S.upper x)
  separated : ∀ x, S.regular x → ∀ j, Function.Injective (S.label j x)
  refines : ∀ j l, j ≤ l → ∀ x y a b,
    S.label l x a = S.label l y b → S.label j x a = S.label j y b

theorem hits_antitone (hg : S.Geometry) (p : Draw t (Fin d)) (i : Fin t) :
    Antitone (S.hits p i) := by
  intro j l hjl
  exact marks_subset (fun r s a b => hg.refines j l hjl (p r) (p s) a b) i

#print axioms hits_antitone

end Schedule
end WindowMoment
