import RealizedLabelsGeometry
import SentinelGridDyadic

/-!
# Turning the selected grid into actual auxiliary labels

A finite grid draw on all projected slow classes determines one
auxiliary frequency for every dyadic exponent and slow letter.
The frequency law, the whole-word count and the sentinel upper
projection all use this same table. We identify its stored values
and rounded labels at each position of the interval.
-/

set_option autoImplicit false

open GeoLabel
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {σ γ β : Type} [Fintype σ] {N C x j : ℕ}

/-- Extend a function on realized letters to the semantic alphabet.
Only its values on the image of the positions are used in the interval. -/
def realize (N : ℕ) (f : ℕ → β) (b : β) : Sites N f :=
  if h : b ∈ (Finset.range (N+1)).image f then ⟨b,h⟩ else site N f 0

theorem realize_at (f : ℕ → β) (hx : x < N) : realize N f (f x) = site N f x := by
  have h : f x ∈ (Finset.range (N+1)).image f :=
    Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩
  apply Subtype.ext
  rw [realize, dif_pos h, site_val f hx.le]

theorem auxRes_cast (j : ℕ) :
    (auxRes j:ℝ) = (2:ℝ) ^ SentinelGrid.exponent (2^j) := by
  unfold auxRes SentinelGrid.exponent
  rw [Nat.cast_pow, Nat.cast_ofNat, show (0.02:ℝ) = 1/50 by norm_num]

variable (S : Schedule) (M : Table σ γ)

abbrev Draw (N C : ℕ) := SentinelGrid.Sample C (Set (Sites N (slow S M)))

def selected (hC : 9 ≤ C) (X : Draw S M N C) : Aux (Slow S M) where
  first := S.dy
  theta j b := SentinelGrid.frequency X (2^j)
    (upper S M ((2^j:ℕ):ℝ) (realize N (slow S M) b))
  nonneg j b := (SentinelGrid.frequency_grid ((by decide : 2 ≤ 9).trans hC) X (2^j)
    (upper S M ((2^j:ℕ):ℝ) (realize N (slow S M) b))).1
  le j b := by
    have h := (SentinelGrid.frequency_grid ((by decide : 2 ≤ 9).trans hC) X (2^j)
      (upper S M ((2^j:ℕ):ℝ) (realize N (slow S M) b))).2.1
    rw [auxRes_cast, grid, mul_assoc]
    exact ((lt_div_iff₀ (by positivity)).mp h).le

variable (hC : 9 ≤ C) (X : Draw S M N C)

theorem theta_at (j : ℕ) (hx : x < N) :
    (selected S M hC X).theta j (slow S M x) =
      SentinelGrid.frequency X (2^j) (upper S M ((2^j:ℕ):ℝ) (site N (slow S M) x)) := by
  simp only [selected, realize_at (slow S M) hx]

theorem selected_label (hj : S.dy ≤ j) (hx : x < N) :
    ((selected S M hC X).label (slow S M) j x : ℤ) =
      SentinelGrid.aux X (2^j)
        (upper S M ((2^j:ℕ):ℝ) (site N (slow S M) x)) x := by
  have he : (selected S M hC X).first ≤ j := hj
  rw [Aux.label, if_pos he, Int.natCast_floor_eq_floor
    (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)), SentinelGrid.aux_formula,
    theta_at S M hC X j hx, auxRes_cast, GeoLabel.gridRound, GeoLabel.grid, mul_assoc]

#print axioms realize_at
#print axioms selected_label

end RealizedLabels
