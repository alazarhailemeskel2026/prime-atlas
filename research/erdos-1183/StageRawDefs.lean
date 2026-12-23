import PredictableSignsWitness
import Mathlib.Data.Finset.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Joint conditioning for local rows and late raw tests

A row and a late raw test have distinct indices even when the events
or supports coincide. Each term in the incidence sum is therefore
counted with its original multiplicity. The same accepted assignments
are used for the raw exclusions and for all deferred-sign products.

ProductLaw records the single-stage conclusion that can be used at
each allowed earlier history. TableLaw also records the local raw
witness exclusions, direct tests on raw signs and the actual row caps.
-/

set_option autoImplicit false
open Finset PredictableSigns StageBudgets
open scoped Classical
noncomputable section

namespace StageRaw

variable {V I J β : Type}

/-- At least one tenth of the sites have each sign. -/
def Balanced (U : Finset V) (x : Config V) : Prop :=
  ∀ b : Bool, U.card ≤ 10 * (U.filter fun v => x v = b).card

/-- The number of assignments in this event divided by the cube size
is the unconditional probability for the two-sided balance test. -/
def lateFailure [Fintype V] [DecidableEq V] (U : Finset V) : Finset (Config V) :=
  univ.filter fun x => ¬Balanced U x

/-- The base of the exponential estimate for one orientation. -/
def balanceRate : ℝ := (2 : ℝ) ^ (0.1 : ℝ) * 3 / 4

/-- Finite probability on the unconditioned fair cube. -/
def probability [Fintype V] [DecidableEq V] (E : Finset (Config V)) : ℝ :=
  (E.card : ℝ) / Fintype.card (Config V)

/-- The law on a fixed assignment set, with the prescribed decision rule. -/
structure ProductLaw [LinearOrder V] (A : Finset (Config V)) (g : Decision V)
    (q : V → β) (τ : ℝ) : Prop where
  positive : A.Nonempty
  unrestricted : ∀ (T : Finset V) (a : V → ℝ), (∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) →
    mean A (gain g a T) ≤ Real.exp (2 * τ * T.card)
  separated : ∀ (T : Finset V) (a : V → ℝ), Set.InjOn q T →
    mean A (gain g a T) = 1
  isolated : ∀ (T U : Finset V) (a : V → ℝ), Isolated q T U →
    (∀ v ∈ T ∪ U, -1 ≤ a v ∧ a v ≤ 1) →
    mean A (gain g a (T ∪ U)) ≤ Real.exp (2 * τ * T.card)

section Table

variable [Fintype V] [LinearOrder V]

/-- The left summands are all raw witness exclusions for their rows.
The right summands are the direct tests on raw signs. -/
def failures (P : Stage V I ℝ) (D : I → Plan V)
    (bad : J → Finset (Config V)) : I ⊕ J → Finset (Config V) :=
  Sum.elim (fun i => rowFailure (P.row i) (D i)) bad

def supports (P : Stage V I ℝ) (U : J → Finset V) : I ⊕ J → Finset V :=
  Sum.elim (fun i => rowSupport (P.row i)) U

/-- The uniform raw law is restricted to this set. -/
def accepted (P : Stage V I ℝ) (D : I → Plan V) (L : Finset I)
    (bad : J → Finset (Config V)) (F : Finset J) : Finset (Config V) :=
  avoid (failures P D bad) (L.disjSum F)

/-- Incident charge upper bound. The late term uses exactly twice the
unconditional probability of each test. -/
def incidence (P : Stage V I ℝ) (D : I → Plan V) (L : Finset I)
    (bad : J → Finset (Config V)) (F : Finset J) (U : J → Finset V) (v : V) : ℝ :=
  (∑ i ∈ L with v ∈ rowSupport (P.row i), rowCharge (P.row i) (D i)) +
    ∑ j ∈ F with v ∈ U j, fairCharge bad j

/-- All raw tests, all listed witness tables, and the output row caps
are imposed pointwise on the same law. -/
structure TableLaw (P : Stage V I ℝ) (t : Plan V) (D : I → Plan V) (L : Finset I)
    (bad : J → Finset (Config V)) (F : Finset J) (q : V → β) (τ : ℝ) : Prop
    extends ProductLaw (accepted P D L bad F) (P.keep t) q τ where
  rawSafe : ∀ x ∈ accepted P D L bad F, ∀ i ∈ L, (P.row i).rawSafe (D i) x
  tests : ∀ x ∈ accepted P D L bad F, ∀ j ∈ F, x ∉ bad j
  cap : ∀ x ∈ accepted P D L bad F, ∀ i ∈ P.priority, ∀ s,
    gain (P.keep t) (amplitude (P.row i) s) t.sites.toFinset x ≤ (P.row i).cap

end Table

/-- Stage parameters, using n = 2^i and the common lower scale cutoff M. -/
def gamma (i : ℕ) : ℝ := (1 / 10 ^ 8) / ((i : ℝ) + 1) ^ 2

def tau (n M : ℕ) : ℝ := (2 : ℝ) ^ (-((max n M : ℕ) : ℝ) ^ (0.89 : ℝ))

/-- Failure-incidence target at a single scale. -/
def allowance (m : ℕ) : ℝ := (2 : ℝ) ^ (-(m : ℝ) ^ (0.91 : ℝ))

#print axioms Balanced
#print axioms TableLaw
#print axioms ProductLaw

end StageRaw
