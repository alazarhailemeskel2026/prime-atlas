import LinearExactSize
import Erdos1183Linear

/-!
# Estimate for Part I

Compare the original power-set problem and the Part I specification in
the Formal Conjectures project at revision e1e1fae55a4e. We use the same
finite ground set, ambient power set, colors and binary closure operations.
The answer is n. No imports from that project are necessary.
-/

set_option autoImplicit false
open Filter Asymptotics
noncomputable section
namespace Erdos1183

theorem estimate :
    (fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n => (n : ℝ)) := by
  simpa only [Spec.equality] using Spec.convert linear_growth

/-- The supremum definition written in full, with no local definitions
in the statement. The family may be empty at score zero. -/
theorem part_I :
    (fun n : ℕ =>
      ((sSup {m : ℕ | ∀ c : Finset (Fin n) → Bool,
        ∃ F : Finset (Finset (Fin n)), m ≤ F.card ∧
          (∃ b : Bool, ∀ A ∈ F, c A = b) ∧
          IsSublattice (F : Set (Finset (Fin n)))} : ℕ) : ℝ))
      =Θ[atTop] (fun n => (n : ℝ)) :=
  Spec.convert linear_growth

/-- A separate exact-cardinality reading of the original guarantee. -/
theorem exact_size :
    (fun n : ℕ =>
      ((sSup {m : ℕ | ∀ c : Finset (Fin n) → Bool,
        ∃ F : Finset (Finset (Fin n)), m = F.card ∧
          (∃ b : Bool, ∀ A ∈ F, c A = b) ∧
          IsSublattice (F : Set (Finset (Fin n)))} : ℕ) : ℝ))
      =Θ[atTop] (fun n => (n : ℝ)) :=
  Spec.convert_exact linear_growth

#print axioms exact_size
#print axioms estimate
#print axioms part_I
end Erdos1183
