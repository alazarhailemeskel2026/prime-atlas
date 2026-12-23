import MatrixLabelScaleSums
import MatrixLabelRows
import Mathlib.Data.Nat.Prime.Defs

/-!
# A common sequence of admissible prime and integer resolutions

A sequence of admissible scales satisfies the prime interval and the
two stated floor relations at every retained fourth power. The auxiliary
comparison F^4 ≤ P needed for the two-letter tests follows directly.
-/

set_option autoImplicit false

namespace MatrixLabel
open Real
noncomputable section

/-- Integer versions of the two floor relations, together with primality. -/
structure Scale.Regular (S : Scale) : Prop where
  prime : S.Q.Prime
  P_low : S.P^4 ≤ S.Q
  P_high : S.Q < (S.P+1)^4
  F_low : S.F^100 ≤ S.Q
  F_high : S.Q < (S.F+1)^100

theorem Scale.Regular.fourth {S : Scale} (h : S.Regular) : S.F^4 ≤ S.P := by
  by_contra! hb
  have h₁ := Nat.pow_le_pow_left (show S.P+1 ≤ S.F^4 by omega) 4
  rw [← pow_mul] at h₁
  exact h.P_high.not_ge (h₁.trans ((Nat.pow_le_pow_right S.fpos (by decide)).trans h.F_low))

structure Schedule (s : ℕ) (c : ℝ) where
  first : ℕ
  positive : 0 < first
  scale : ℕ → Scale
  regular : ∀ j, (scale j).Regular
  interval : PrimeInterval first s c (fun j => (scale j).Q)

#print axioms Scale.Regular.fourth

end
end MatrixLabel
