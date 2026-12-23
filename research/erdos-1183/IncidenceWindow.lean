import IncidenceActual
import IncidenceCodes
import WindowMomentValues
import WindowMomentPrices

/-!
# Scalar cost of a window with realized site data

This theorem specializes the numerical argument to the same alphabet
and stage choices as the canonical schedule. It uses the one matrix
frequency estimate at the higher cutoff and the high sentinel bound.
The result holds for the exact replacement price in the finite moment.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace Incidence
open GeoLabel RealizedLabels Erdos1183.CubicLabel Erdos1183.CubicLabel.Supply
variable {σ γ V Q : Type} [Fintype σ] {m d k x₀ N : ℕ} {c C L : ℝ}
    {W : WindowMoment.Schedule V Q d k} {p : ForcedWord.Config}
    {S : GeoLabel.Schedule} {T : Table σ γ} {F : Aux (Slow S T)}

namespace Uses

/-- The numerical conditions now depend only on the scale and fixed
parameters. The lower bound on the charge of each class follows from
the prime interval for the chosen fourth-power schedule. -/
theorem values (u : Uses W T p m x₀)
    (s : Incidence.Scale p.lower C m) (hC : 1700 ≤ C)
    (hU : p.U m ≤ 2*m) (hα : p.α ≤ 1/4000) (hk : k < 2*p.t m)
    (hs : W.Scales m (extension d)) (hm : W.main ↔ p.Main m k)
    (hρ : logb 2 W.ρ⁻¹ ≤ C)
    (h : MatrixLabel.PrimeInterval T.first (Fintype.card σ) c (fun j => (T.scale j).Q))
    (hn : 0 < Fintype.card σ) (hc : 3*p.lower ≤ c)
    (hK : deficit c T.first (Fintype.card σ) ≤ C) :
    Values W p.lower C m (extension d) := by
  have h₀ : 0 ≤ c := by linarith [p.lower_pos]
  exact hs.values ((by decide : 1 ≤ 2).trans s.large) hC
    (length p hα hk) (hm.trans (main_range p hk)) hρ
    (u.minBits s (by linarith) h hn h₀ hc hK) (u.omissions s (by linarith) hU)

/-- The scalar budget for the actual price, with replacement and
without assumptions on any previously sampled start. -/
theorem cost (u : Uses W T p m x₀)
    (s : Incidence.Scale p.lower C m) (hC : 1700 ≤ C)
    (hU : p.U m ≤ 2*m) (hα : p.α ≤ 1/4000) (hk : k < 2*p.t m)
    (hs : W.Scales m (extension d)) (hm : W.main ↔ p.Main m k)
    (hρ : logb 2 W.ρ⁻¹ ≤ C) (hρ' : W.ρ ≤ 1)
    (h : MatrixLabel.PrimeInterval T.first (Fintype.card σ) c (fun j => (T.scale j).Q))
    (hn : 0 < Fintype.card σ) (hc : 3*p.lower ≤ c)
    (hK : deficit c T.first (Fintype.card σ) ≤ C)
    (hd : ForcedWord.AtScale m d)
    (hg : Matches S T F modulus (fun j => mesh (modulus j)) N x₀ m L W)
    (hf : W.main → SentinelGrid.FrequentBound W.regular W.upper m W.H)
    (hp : ∀ f ∈ u.classes.all, MatrixPairs T m x₀ k (u.classes.cell f) (MarkerReal.B T p m f)
      (C*(m:ℝ)^(9/10:ℝ))) :
    WindowMoment.CostBound (t := m^2) W.price (4 * W.ρ⁻¹ + 1) := by
  have v := u.values s hC hU hα hk hs hm hρ h hn hc hK
  exact u.classes.realized_cost hg s (by linarith) hd.step_pos v hs.i₁
    (u.count s (by linarith) hU v.short) hf hp (W.price_case hρ')

#print axioms values
#print axioms cost
end Uses
end Incidence
