import LabelHeavyRealized
import GeoLabelHeavy

/-!
# Middle-family incidence on the enlarged letters

Choose the cutoff once for the fixed matrix dimension, lower length
ratio and forcing probability. Every experiment on the retained
schedule satisfies the heavy component of the fixed-length incidence
estimate, independently of its length, including the empty interval.
-/

set_option autoImplicit false
open ForcedWord GeoLabel RealizedLabels
noncomputable section

namespace LabelHeavy

variable {r p : ℝ}

theorem heavy_after (s : ℕ) (hr : 0 < r) (hp : 0 < p) :
    ∃ m₀ : ℕ, ∀ {σ γ : Type} [Fintype σ], Fintype.card σ = s →
      ∀ (S : Schedule) (M : Table σ γ) (c : Config) (N C : ℕ) (F : Aux (Slow S M)),
      c.lower = r → m₀ ≤ c.start → Retained c S M →
      Through.Grid c N C S.geo (slow S M) F →
      Through.Heavy c N (slow S M) (extend (slow S M) S.geo F) p :=
  heavy_of_estimate s hr hp
    (GeoLabel.heavy_bits (T:=1) (D:=2) zero_lt_one (by norm_num) (share_pos hr hp))

#print axioms heavy_after

end LabelHeavy
