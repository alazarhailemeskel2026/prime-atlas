import LocalDeletionScales

/-!
# Simultaneous scale inequalities for the weighted monitors

For scale m the incoming through-sum exponent is Γ. Its normalization
includes an extra r bits. This leaves 2r bits for individual records
and 6r bits for the detection threshold of the separated lists.
Only the choice of a sufficiently large scale depends on C.
-/

set_option autoImplicit false
open Filter Real
noncomputable section
namespace MonitorExp

def r (m : ℕ) := (m:ℝ) ^ (0.975:ℝ)
def M (m : ℕ) (Γ : ℝ) := (2:ℝ) ^ (Γ + r m)
def A (m : ℕ) := (2:ℝ) ^ (2 * r m)
def H (m : ℕ) := (2:ℝ) ^ (6 * r m)
def t (m : ℕ) := m^2

/-- Bounds at one scale common to all stages, classes and orientations. -/
structure Bounds (C : ℝ) (m : ℕ) : Prop where
  one : 1 ≤ m
  individual : 1 ≤ A m
  threshold : 16 ≤ H m
  total : ∀ Γ : ℝ, M m Γ * (1 + (m:ℝ) * H m) ≤ (2:ℝ) ^ (Γ + 8 * r m)
  atom : ∀ Γ : ℝ, M m Γ * A m = (2:ℝ) ^ (Γ + 3 * r m)
  blocked : ((t m : ℝ) + ((t m : ℝ) * m)^4 * (2:ℝ) ^ (C * (m:ℝ) ^ (0.8:ℝ))) *
    A m ≤ H m / 2
  separated : (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) / A m ≤ (2:ℝ) ^ (-((m:ℝ) ^ (0.91:ℝ)))
  sheets : (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) * m * (2:ℝ) ^ (C * m) * m * 2 *
    ((2:ℝ) ^ (C * m) + 1) * (32 / H m) ^ t m ≤ (2:ℝ) ^ (-((m:ℝ) ^ (2.9:ℝ)))
  light : (2:ℝ) ^ (C * (m:ℝ) ^ (0.90:ℝ)) / (2:ℝ) ^ ((m:ℝ) ^ (0.94:ℝ)) ≤
    (2:ℝ) ^ (-((m:ℝ) ^ (0.91:ℝ)))
  four : (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) * (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) +
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) ≤ exp ((4*C) * (m:ℝ) ^ (0.30:ℝ))

end MonitorExp
