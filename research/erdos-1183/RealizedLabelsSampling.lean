import RealizedLabelsStages
import ForcedWordSlow
import RealizedLabelsMatrix
import MatrixLabelControl
import MatrixLabelScaleBuild
import ForcedWordRegular

/-!
# A common finite draw for all windows in the interval

A single frequency array gives all matrix letters and controls every
short exceptional set. Its grid is chosen at the required resolution
before the auxiliary draw or the stage tests.
-/

set_option autoImplicit false
open ForcedWord GeoLabel
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {ε A : ℝ} {D : Dimensions ε}
  {c : Config} {N m₀ : ℕ} {C K : ℝ}

def denominator (N : ℕ) := 2^(N+1) * (N+1)^2

/-- The extra row makes the horizon positive even on the empty interval. -/
structure Sampled (D : Dimensions ε) (G : MatrixLabel.Schedule D.s D.c)
    (c : Config) (N : ℕ) (C K : ℝ) where
  draw : Fin (N+1) → MatrixProb.Draw (Fin D.s) (Fin (denominator N))
  valid : ∀ m ≥ c.start, m < N+1 →
    MatrixLabel.Selected.{0,0} G ρ (Nat.succ_pos N) draw m C K

variable {G : MatrixLabel.Schedule D.s D.c}

theorem sampled (h : MatrixLabel.Supplied.{0,0} G (Fin D.s) ρ m₀ C K)
    (hm : m₀ ≤ c.start) (N : ℕ) : Nonempty (Sampled D G c N C K) := by
  obtain ⟨w,hw⟩ := h (N:=denominator N) (Nat.succ_pos N) le_rfl
  exact ⟨⟨w,fun m h' => hw m (hm.trans h')⟩⟩

namespace Sampled
variable (w : Sampled D G c N C K)

/-- Actual marks are read from the scale-dependent lookahead in
MarkerReal.code. The raw table carries no extra mark. -/
abbrev table : Table (Fin D.s) Unit :=
  Band.table (Nat.succ_pos N) G w.draw (fun _ _ _ _ => ())

theorem calibrated : MarkerReal.Calibrated w.table D.c :=
  Band.table_calibrated (Nat.succ_pos N) G w.draw (fun _ _ _ _ => ())
    (Fintype.card_fin D.s) ((by decide : 2 ≤ 10).trans D.side) D.c_pos
    (D.c_small.trans (by norm_num))

theorem sparse (S : Schedule) (hl : c.lower = D.lower) : Sparse S w.table c N := by
  intro x m d k h hk
  have hm : m < N+1 := h.scale_lt.trans (Nat.lt_succ_self _)
  have hsel := w.valid m h.start hm
  obtain ⟨I,hI,hc⟩ := hsel.atoms
  have hlo : c.lower ≤ ρ/1000000*D.c := by
    rw [hl]
    norm_num [Dimensions.lower,b]
  exact Band.schedule_sparse (cfg:=c) (x:=x) (Nat.succ_pos N) G S w.draw
    (fun _ _ _ _ => ()) hsel.ready (Fintype.card_fin _) hm h.step (ratio_band m) hlo
    hsel.outside hI hc (fun _ e => e) h.three hk

end Sampled

#print axioms sampled
#print axioms Sampled.calibrated
#print axioms Sampled.sparse

end RealizedLabels
