import GeoLabelSphere
import GeoLabelRates

/-!
# Enlargement by norm and auxiliary coordinates

The dyadic frequencies may be functions of a slow letter. For the
heavy-site count only the size restriction on each fixed frequency
is needed. Dependence just on the corresponding upper projection
and the discrete denominator are separate restrictions for uses
that require them. Values below the first dyadic index are zero.
-/

set_option autoImplicit false

namespace GeoLabel

noncomputable section

def auxRes (j : ℕ) : ℕ := 2^⌊((2^j:ℕ):ℝ)^(0.02:ℝ)⌋₊

theorem auxRes_pos (j : ℕ) : 0 < auxRes j := by unfold auxRes; positivity

structure Aux (β : Type*) where
  first : ℕ
  theta : ℕ → β → ℝ
  nonneg : ∀ j b, 0 ≤ theta j b
  le : ∀ j b, theta j b * grid (2^j) * auxRes j ≤ 1

variable {β : Type*}

def Aux.label (F : Aux β) (slow : ℕ → β) (j n : ℕ) : ℕ :=
  if F.first ≤ j then
    ⌊(auxRes j:ℝ) * Int.fract (F.theta j (slow n) * grid (2^j) *
      nearest ((n:ℝ) / grid (2^j)))⌋₊
  else 0

theorem Aux.label_lt (F : Aux β) (slow : ℕ → β) (j n : ℕ) :
    F.label slow j n < auxRes j := by
  have hp := auxRes_pos j
  unfold label
  split
  · have h : 0 < (auxRes j:ℝ) := by exact_mod_cast hp
    exact (Nat.floor_lt (mul_nonneg h.le (Int.fract_nonneg _))).mpr
      (mul_lt_of_lt_one_right h (Int.fract_lt_one _))
  · exact hp

def extend (slow : ℕ → β) (j₀ : ℕ) (F : Aux β) (n : ℕ) :=
  (slow n, (fun j (_ : j₀ ≤ j) => sphere (index j) n), (fun j => F.label slow j n))

#print axioms Aux.label_lt

end
end GeoLabel
