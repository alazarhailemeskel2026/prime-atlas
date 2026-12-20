import Std
set_option autoImplicit false
namespace Cube.Optimal

/-- Append a single checked case to a bounded universal statement.
    Giving the kernel small independent arithmetic checks limits peak memory. -/
theorem pushCase {p : Nat → Prop} {n : Nat} (prev : ∀ i, i < n → p i)
    (last : p n) : ∀ i, i < n+1 → p i := by
  intro i hi
  by_cases h : i=n
  · rw [h]; exact last
  · exact prev i (by omega)

theorem noCases {p : Nat → Prop} : ∀ i, i < 0 → p i := fun i hi => False.elim (Nat.not_lt_zero i hi)
end Cube.Optimal
