import MaskInductionCells
import MaskInductionWindows

/-!
# Local data for a moderate band

The primary scale d and secondary scale g use integral dyadic lower
endpoints. The top band starts at the largest power of two not
exceeding the scale and contains all larger weights. The parameter
r is the reciprocal of the relative cutoff. The variables m and b
are the row count and the number of strictly higher active atoms.

A secondary assignment can be indexed by original ideals, with t
recording their projected levels. This keeps their multiplicities.
For a primary assignment t is simply the ordinary cardinality.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct MaskInduction
open scoped Classical
noncomputable section

namespace SumsetModerate.Bands

structure Cluster {α : Type} (P : Candidate) (d r : ℕ) (V : Finset α)
    (t : α → ℕ) (c : Cell P.carrier) (g m b : ℕ) : Prop where
  nonempty : V.Nonempty
  level : ∀ x ∈ V, c.At (t x)
  pos : 0 < g
  le : g ≤ d
  many : 0 < m
  eligible : d ≤ 10^6 * g * m^2
  row : ∃ X ⊆ c.H, X.card = m ∧ ∀ x ∈ X,
    g ≤ P.weight x ∧ (P.weight x < 2*g ∨ d < 2*g)
  higher : ∃ X ⊆ c.H, X.card = b ∧ ∀ x ∈ X, 2*g ≤ P.weight x
  top : d < 2*g → b = 0
  heavy : ∀ x ∈ V, ∀ u ∈ U P.carrier (t x), g ≤ r*P.weight u → u ∈ c.H
  moving : ∀ u ∈ c.Q, r*P.weight u < g

structure Primary (P : Candidate) (d r : ℕ) (κ : ℝ) (V : Finset (Finset P.carrier))
    (c : Cell P.carrier) (g m b : ℕ) : Prop extends Cluster P d r V Finset.card c g m b where
  light : ∀ J ∈ V, (WeightedPoset.mass P.weight
      ((U P.carrier J.card).filter fun u => r*P.weight u < g):ℝ) ≤ κ*g*m/100
  maximal : ∀ J ∈ V, ∀ X ⊆ U P.carrier J.card, ∀ D v : ℕ, 0 < D → d = v*D →
    v ≤ X.card+1 → (∀ u ∈ X, P.weight u = D) → X.card ≤ m

variable {α : Type} {P : Candidate} {d r g m b : ℕ} {V : Finset α}
    {t : α → ℕ} {c : Cell P.carrier}

theorem Cluster.ratio (h : Cluster P d r V t c g m b) :
    (d:ℝ) / g ≤ 10^6 * (m:ℝ)^2 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr h.pos),mul_right_comm]
  exact_mod_cast h.eligible

theorem Cluster.row_le (h : Cluster P d r V t c g m b) : m ≤ c.H.card := by
  obtain ⟨X,hX,hc,_⟩ := h.row
  exact hc.ge.trans (card_le_card hX)

theorem Cluster.higher_le (h : Cluster P d r V t c g m b) : b ≤ c.H.card := by
  obtain ⟨X,hX,hc,_⟩ := h.higher
  exact hc.ge.trans (card_le_card hX)

/-- Both the exponential saving and the error are summed by the
same finite switching estimate, with different labels. -/
def chargeFactor (r : ℕ) (τ : ℝ) :=
  (6 * (r:ℝ) + 4) * (series τ + series 0.001)

theorem chargeFactor_nonneg (r : ℕ) (τ : ℝ) : 0 ≤ chargeFactor r τ :=
  mul_nonneg (by positivity) (add_nonneg (series_nonneg _) (series_nonneg _))

#print axioms Cluster.ratio
#print axioms chargeFactor_nonneg
end SumsetModerate.Bands
