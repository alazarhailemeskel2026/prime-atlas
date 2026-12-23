import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.SupClosed
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Standalone specifications for Erdős–Ulam 1183

No proof modules are imported. For the first specification see the
Formal Conjectures statement of Part I at revision e1e1fae55a4e,
FormalConjectures/ErdosProblems/1183.lean, lines 33–51 and 74–75.
The exact-size reading and a direct pair of bounds are included here
as separate tests. The last two definitions are negative controls.
-/

set_option autoImplicit false
open Filter Asymptotics
noncomputable section
namespace Question1183

def count (size : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ paint : Finset (Fin n) → Bool,
    ∃ family : Finset (Finset (Fin n)),
      size k family.card ∧
      (∃ color : Bool, ∀ X ∈ family, paint X = color) ∧
      IsSublattice (family : Set (Finset (Fin n)))}

def order : Prop :=
  (fun n : ℕ => (count (· ≤ ·) n : ℝ)) =Θ[atTop] (fun n => (n : ℝ))

def prescribedSize : Prop :=
  (fun n : ℕ => (count (· = ·) n : ℝ)) =Θ[atTop] (fun n => (n : ℝ))

def closed {n : ℕ} (sets : Finset (Finset (Fin n))) : Prop :=
  ∀ x ∈ sets, ∀ y ∈ sets, x ∪ y ∈ sets ∧ x ∩ y ∈ sets

def elementary : Prop :=
  ∃ (coefficient : ℕ) (shade : ℕ → Bool), ∀ dimension : ℕ,
    (∀ paint : Finset (Fin dimension) → Bool,
      ∃ (b : Bool) (sets : Finset (Finset (Fin dimension))),
        sets.Nonempty ∧ (∀ x ∈ sets, paint x = b) ∧ closed sets ∧
        dimension + 1 ≤ 2 * sets.card) ∧
    (∀ (b : Bool) (sets : Finset (Finset (Fin dimension))),
      (∀ x ∈ sets, shade x.card = b) → closed sets →
        sets.card ≤ coefficient * (dimension + 1))

def quadraticControl : Prop :=
  (fun n : ℕ => (count (· ≤ ·) n : ℝ)) =Θ[atTop] (fun n => (n : ℝ)^2)

def unionControl : Prop :=
  (fun n : ℕ => ((sSup {k : ℕ | ∀ paint : Finset (Fin n) → Bool,
    ∃ sets : Finset (Finset (Fin n)), k ≤ sets.card ∧
      (∃ b : Bool, ∀ x ∈ sets, paint x = b) ∧
      SupClosed (sets : Set (Finset (Fin n)))} : ℕ) : ℝ))
    =Θ[atTop] (fun n => (n : ℝ))

end Question1183
