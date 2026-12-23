import IncidenceWindow
import IncidenceControl

/-!
# Payment at the common finite draw

This result uses one scale cutoff for any finite length of the
frequency table and for every origin of a window. The two draws needed
here are the matrix pair estimate and the high-sentinel estimate.
Neither depends on the particular list of moment starts.
-/

set_option autoImplicit false
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Incidence
open ForcedWord.Band RealizedLabels Erdos1183.CubicLabel Erdos1183.CubicLabel.Supply
variable {σ γ V Q : Type} [Fintype σ] {m d k x₀ L s N Y : ℕ} {a c C K L₀ : ℝ}
    {W : WindowMoment.Schedule V Q d k} {p : ForcedWord.Config}
    {hL : 0 < L} {G : MatrixLabel.Schedule s c}
    {w : Fin L → MatrixProb.Draw σ (Fin N)}
    {mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ}
    {S : GeoLabel.Schedule} {F : GeoLabel.Aux (Slow S (table hL G w mark))}

/-- All parameters of this coefficient are fixed before the cutoff. -/
def coefficient (G : MatrixLabel.Schedule s c) (B shift : ℕ) (K ρ : ℝ) : ℝ :=
  1700 + B + shift + |2*K| + |logb 2 ρ⁻¹| + |deficit c G.first s|

theorem choose_scale (ha : 0 < a) (G : MatrixLabel.Schedule s c)
    (B shift : ℕ) (K ρ : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, Incidence.Scale a (coefficient G B shift K ρ) m :=
  eventually_atTop.mp (scale_eventually ha _)

/-- Fresh-start bound for the actual selected branches. L is the
number of sampled exponents, N the frequency denominator, and Y
the interval length in the finite experiment. -/
theorem cost
    (u : Uses W (table hL G w mark) p m x₀)
    (z : Incidence.Scale p.lower (coefficient G p.B p.shift K W.ρ) m)
    (hs : W.Scales m (extension d)) (hmain : W.main ↔ p.Main m k)
    (hρ : W.ρ ≤ 1) (hα : p.α ≤ 1/4000)
    (hσ : Fintype.card σ = s) (hn : 0 < s) (hc : 3*p.lower ≤ c)
    (hm : m < L) (hd : ForcedWord.AtScale m d) (hk : k < 2*p.t m)
    (hg : Matches S (table hL G w mark) F modulus (fun j => mesh (modulus j)) Y x₀ m L₀ W)
    (hp : MatrixLabel.PairControl.{0,0} G hL w m K)
    (hf : W.main → SentinelGrid.FrequentBound W.regular W.upper m W.H) :
    WindowMoment.CostBound (t := m^2) W.price (4 * W.ρ⁻¹ + 1) := by
  let C := coefficient G p.B p.shift K W.ρ
  have h₀ := Nat.cast_nonneg (α := ℝ) p.B
  have h₁ := Nat.cast_nonneg (α := ℝ) p.shift
  have h₂ := abs_nonneg (2*K)
  have h₃ := abs_nonneg (logb 2 W.ρ⁻¹)
  have h₄ := abs_nonneg (deficit c G.first s)
  have hC : 1700 ≤ C := by unfold C coefficient; linarith
  have hpos : 0 ≤ C := by linarith
  have hK : 2*K ≤ C := by unfold C coefficient; linarith [le_abs_self (2*K)]
  have hB : (p.B:ℝ) ≤ C := by unfold C coefficient; linarith
  have hshift : (p.shift:ℝ) ≤ C := by unfold C coefficient; linarith
  have hlog : logb 2 W.ρ⁻¹ ≤ C := by
    unfold C coefficient
    linarith [le_abs_self (logb 2 W.ρ⁻¹)]
  have hdef : deficit c (table hL G w mark).first (Fintype.card σ) ≤ C := by
    rw [hσ]
    change deficit c G.first s ≤ C
    unfold C coefficient
    linarith [le_abs_self (deficit c G.first s)]
  have hint : MatrixLabel.PrimeInterval (table hL G w mark).first (Fintype.card σ)
      c (fun j => ((table hL G w mark).scale j).Q) := by
    rw [hσ]
    exact G.interval
  have hcard : 0 < Fintype.card σ := by rwa [hσ]
  exact u.cost z hC (z.edge_le hshift) hα hk hs hmain hlog hρ hint hcard hc hdef hd hg hf
    (fun f _ => control u z hpos hK hshift hB hσ hm hd hk hp f)

#print axioms choose_scale
#print axioms cost
end Incidence
