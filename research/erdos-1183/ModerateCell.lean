import ModerateCellCharge
import MaskBandModerateData

/-!
# Active weight and new persistent weight at a moderate cell

The band estimate applies at assigned levels only. Projection puts
every moving active atom back into that level in the original poset.
The same estimate also controls the additional persistent factors
of a primary terminal piece and of a secondary piece in the pool.
-/

set_option autoImplicit false
namespace SumsetModerate.Cells
open Finset PilotTransfer WeightedPoset WeightedLevel LevelProduct MaskInduction
open scoped Classical
noncomputable section

theorem leaf_nonempty {α : Type} {H : Candidate} {d r g m b : ℕ}
    {V : Finset α} {t : α → ℕ} {c : Cell H.carrier} {p : Leaf H.carrier}
    (h : Bands.Cluster H d r V t c g m b) (hp : p ∈ leaves c) : p.cell.H.Nonempty :=
  card_pos.mp (h.many.trans_le (h.row_le.trans (card_le_card (persistent_inside hp))))

theorem secondary_inside {P : Type} [PartialOrder P] [Fintype P]
    (c : Cell P) (p : Leaf ↥c.Q₀) : spread p.cell.Q ⊆ c.Q :=
  (spread_subset _).trans c.Q₀_subset

variable {H : Candidate} {d r g m b : ℕ} {κ : ℝ} {c : Cell H.carrier}
variable {V D : Finset (Finset H.carrier)} {I B₀ R₀ F Q : Finset H.carrier}

/-- All active atoms which move in this cell satisfy the light bound. -/
theorem light_mass (hv : Bands.Primary H d r κ V c g m b) (hi : I ∈ V)
    {S : Finset H.carrier} (ha : S ⊆ U H.carrier I.card) (hq : S ⊆ c.Q) :
    100 * (mass H.weight S : ℝ) ≤ κ*g*m := by
  have hs : S ⊆ (U H.carrier I.card).filter (fun u => r*H.weight u < g) :=
    fun _ h => mem_filter.mpr ⟨ha h,hv.moving _ (hq h)⟩
  have hh := (Nat.cast_le.mpr (mass_mono H.weight hs)).trans (hv.light I hi)
  rw [mul_comm]
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mp hh

/-- This single inequality covers the primary, pooled and twice
projected moving levels. -/
theorem light (hv : Bands.Primary H d r κ V c g m b)
    (h : Chosen H B₀ R₀ F Q D) (hsub : D ⊆ V) (hq : Q ⊆ c.Q) (hi : I ∈ D) :
    100 * (activeMass (moving H B₀ Q) (piece Q I) : ℝ) ≤ κ*g*m := by
  have hs := projected_active h hi
  have hh := light_mass hv (hsub hi) (hs.trans inter_subset_left)
    (hs.trans (inter_subset_right.trans hq))
  rw [spread_mass] at hh
  exact hh

theorem extra_mass (hv : Bands.Primary H d r κ V c g m b) {p : Leaf H.carrier}
    (hp : p ∈ leaves c) (hsub : D ⊆ V) (hn : (atLeaf D p).Nonempty) :
    100 * (mass H.weight (p.extra c) : ℝ) ≤ κ*g*m := by
  obtain ⟨J,hJ⟩ := hn
  obtain ⟨hj,ht⟩ := mem_atLeaf.mp hJ
  exact light_mass hv (hsub hj)
    (extra_free.trans (sdiff_subset.trans (Cell.H_active ht))) (extra_free.trans (extra_inside hp))

theorem secondary_mass (hv : Bands.Primary H d r κ V c g m b)
    {e : Cell ↥c.Q₀} {p : Leaf ↥c.Q₀}
    (hp : p ∈ leaves e) (hsub : D ⊆ V) (hd : D ⊆ c.central)
    (hn : (atSecondary c D p).Nonempty) :
    100 * (mass H.weight (spread p.cell.H) : ℝ) ≤ κ*g*m := by
  have hc := secondary_choice (H := H) hp hd (fun J hj => hv.level J (hsub hj)) hn
  obtain ⟨J,hJ⟩ := hn
  exact light_mass hv (hsub (mem_atSecondary.mp hJ).1)
    (subset_union_right.trans (hc.active J hJ)) ((spread_subset _).trans c.Q₀_subset)

#print axioms leaf_nonempty
#print axioms light
#print axioms extra_mass
#print axioms secondary_mass
end
end SumsetModerate.Cells
