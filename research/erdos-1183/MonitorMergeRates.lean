import RealizedLabelsParameters
import MarkerRealRates
import StageLawArray
import LocalDeletionSection

/-!
# Uniform room for the realized marker charges

Choose the threshold before the interval or its marker choices are
known. The sublinear part of every regular cost is then absorbed in
one additional copy of the nominal linear term. The repeated charge
is smaller than the length allowance throughout the main range.
-/

set_option autoImplicit false
open Filter RealizedLabels StageLaw
open LocalDeletion.Marker.Data (Constants repeatCost)
open scoped Classical Topology
noncomputable section

namespace MonitorMerge

variable {ε C : ℝ} {D : Dimensions ε} {m t : ℕ}

structure PriceRoom (D : Dimensions ε) (C : ℝ) (t : ℕ) : Prop where
  large : 3080 ≤ C
  margin : ∀ m ≥ t, Balance.Margin D.lower C m
  rate : ∀ m ≥ t, MarkerReal.topError D.s * (m:ℝ)^(3/4:ℝ) ≤ D.c * m

theorem price_room_after (D : Dimensions ε) (C : ℝ) (hC : 3080 ≤ C) :
    ∃ t : ℕ, ∀ n ≥ t, PriceRoom D C n := by
  obtain ⟨t,ht⟩ := Balance.margin D.lower_pos (show 0 ≤ C by linarith only [hC])
  have hv := LocalDeletion.Marker.Scale.dominate
    (by norm_num : (3/4:ℝ) < 1) (MarkerReal.topError D.s) D.c_pos
  obtain ⟨u,hu⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually hv)
  refine ⟨max t u,fun n hn => ⟨hC,fun m hm => ht m ((le_max_left _ _).trans (hn.trans hm)),?_⟩⟩
  intro m hm
  simpa only [Real.rpow_one] using hu m ((le_max_right _ _).trans (hn.trans hm))

theorem repeated_cost (D : Dimensions ε) (p : Constants) (hp : p.c = D.c) (m : ℕ) :
    repeatCost p ratio m ≤ D.lower*m/20 := by
  rw [repeatCost,hp,Dimensions.lower]
  have hm : 0 ≤ D.c * m := mul_nonneg D.c_pos.le (Nat.cast_nonneg _)
  unfold ratio b ρ
  linarith only [hm]

theorem PriceRoom.regular_cost {σ γ : Type} [Fintype σ]
    {M : GeoLabel.Table σ γ} {r : ForcedWord.Config}
    (h : PriceRoom D C t) (hcal : MarkerReal.Calibrated M D.c) (ha : r.α = D.α)
    (hs : Fintype.card σ = D.s) (hm : t ≤ m) (h₁ : 1 ≤ m)
    (he : MarkerReal.Window m (r.U m)) (f : MarkerReal.Code) :
    MarkerReal.B M r m f ≤ r.α*m/80 := by
  refine (hcal.B_bounds r h₁ he f).2.trans ?_
  rw [hs,ha]
  have hd := mul_le_mul_of_nonneg_right D.c_lt.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hp : 0 ≤ D.c * m := mul_nonneg D.c_pos.le (Nat.cast_nonneg _)
  linarith only [hd,hp,h.rate m hm]

#print axioms price_room_after
#print axioms repeated_cost
#print axioms PriceRoom.regular_cost
end MonitorMerge