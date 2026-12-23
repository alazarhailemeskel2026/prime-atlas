import IncidenceFinal
import IncidenceCanonical
import SentinelGridStatement

/-!
# From the common draws to the complete scalar cost

The matrix pair frequencies and the grid draw are fixed across the
entire experiment. A full record of every ordinary regular start at
the main lengths is available in the experiment of marker words.
These inputs give one scalar budget for every fitting window, using
its actual matrix class, upper sentinel letters and cubic prefixes.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace Incidence
open ForcedWord.Band RealizedLabels

variable {σ γ : Type} [Fintype σ] {m d k x₀ L s N Y C M₀ : ℕ} {a c K L₀ : ℝ}
    {hL : 0 < L} {G : MatrixLabel.Schedule s c}
    {w : Fin L → MatrixProb.Draw σ (Fin N)}
    {mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ}
    {S : GeoLabel.Schedule} {hC : 9 ≤ C}

local notation "M" => table hL G w mark

theorem cost_of_uniform
    [DecidableEq (Sites Y (slow S M))]
    {E : MarkerReal.Experiment (Sites Y (slow S M))}
    {X : Draw S M Y C}
    {ρ : ℝ} (hpos : 0 < ρ) (hρ : ρ ≤ 1)
    (regular supply : Fin d → Prop)
    (z : Incidence.Scale E.c.lower (coefficient G E.c.B E.c.shift K ρ) m)
    (hE : MonitorMerge.Complete E) (hN : E.N = Y)
    (hs : E.slow = site Y (slow S M)) (hu : E.upper = upper S M)
    (hα : E.c.α ≤ 1/100000)
    (hσ : Fintype.card σ = s) (hn : 0 < s) (hc : 3*E.c.lower ≤ c)
    (hm : E.M ≤ m) (hm' : m < L) (hd : ForcedWord.AtScale m d)
    (h₂ : 2 ≤ k) (hk : k < 2*E.c.t m)
    (hfit : x₀ + PilotTransfer.windowSpan d k ≤ Y)
    (hr : ∀ x, regular x → Function.Injective (fun i : Fin k =>
      high S M ((m:ℝ)/L₀) (position x₀ x i)))
    (ho : ∀ x, regular x → E.c.ordinary m (x₀+x.val) d k)
    (hp : MatrixLabel.PairControl.{0,0} G hL w m K)
    (ha : E.c.lower = a)
    (hg : SentinelGrid.Uniform
      (SentinelGrid.fromWords E.word (SentinelGrid.realKey S M L₀ Y)) a L₀ M₀ X)
    (h₀ : M₀ ≤ m) (hdy : ((2^S.dy:ℕ):ℝ) ≤ threshold m) :
    let U := canonical S M (selected S M hC X) Y x₀ m d k E.c ρ hpos regular supply
    WindowMoment.CostBound (t := m^2) U.price (4 * ρ⁻¹ + 1) := by
  have hvis : threshold m ≤ (m:ℝ)/L₀ :=
    (hg.visible m h₀).1.le.trans (hg.visible m h₀).2
  have H := canonical_matches S M (selected S M hC X) Y x₀ m d k E.c ρ hpos regular supply
    ((by decide : 1 ≤ 2).trans z.large) hfit hvis hr
  have hscl := canonical_scales S M (selected S M hC X) Y x₀ m d k E.c ρ hpos regular supply
  have huses := canonical_uses S M (selected S M hC X) Y x₀ m d k E.c ρ hpos regular supply
  exact cost huses z hscl Iff.rfl hρ (by linarith only [hα]) hσ hn hc hm' hd hk H hp
    (SentinelGrid.schedule_frequency H hE hN hs hu hm h₂ hd ho hα ha hg h₀ hdy
      hscl.H (fun h => h))

#print axioms cost_of_uniform
end Incidence
