import ForcedWordTable
import ForcedWordUnrestricted
import MarkerRealAsymptotic
import RealizedLabelsSlow

/-!
# Incidence through one prescribed enlarged letter for the actual table

A calibrated table gives the one-anchor slow-word bound at every
sufficiently late scale. The retained indices are shared with the
ordinary-word test. The late-start choice is uniform over all finite
intervals and all table draws, mark functions and auxiliary grids.
-/

set_option autoImplicit false

open Filter GeoLabel RealizedLabels
noncomputable section
namespace ForcedWord

variable {σ γ : Type} [Fintype σ] {s T n : ℕ} {c : ℝ}

theorem Band.table_calibrated (hT : 0 < T) (G : MatrixLabel.Schedule s c)
    (w : Fin T → MatrixProb.Draw σ (Fin n))
    (mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ)
    (hs : Fintype.card σ = s) (hr : 2 ≤ s) (hp : 0 < c) (hc : c ≤ 1) :
    MarkerReal.Calibrated (Band.table hT G w mark) c := by
  subst s
  exact MarkerReal.Calibrated.of_schedule G hr hp hc rfl rfl

namespace Through

variable {cfg : Config} {m k d : ℕ}

theorem short_span (hd : AtScale m d) (hk : k ≤ cfg.h m) :
    ((k:ℝ)-1)*d < (2:ℝ)^cfg.U m := by
  have ht : (k:ℝ)*d ≤ (2:ℝ)^cfg.U m := by
    have h₂ : k*d ≤ 2*k*d := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h₂.trans (cfg.span hd hk)
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.step_pos
  linarith only [hp,ht]

theorem slow_calibrated {N : ℕ} {S : Schedule} {M : Table σ γ}
    (h : ∀ m ≥ cfg.start, Room cfg m)
    (hr : ∀ m ≥ cfg.start, MarkerReal.Ready (Fintype.card σ) cfg.shift m)
    (ht : Retained cfg S M) (hc : MarkerReal.Calibrated M c) :
    SlowBits cfg N (slow S M) := by
  intro m hm k hk hk' i hi b
  let P := fun z : Start => AtScale m z.2 ∧ Inside N z.1 z.2 k ∧
    cfg.ordinary m z.1 z.2 k ∧ slow S M (z.1 + i*z.2) = b
  exact MarkerReal.one_anchor (P := P) Prod.fst Prod.snd hc ht (hr m hm)
    ((h m hm).length_le hk') hk (fun _ hz => hz.2.2.1)
    (fun _ hz => short_span hz.1 hk') ⟨i,hi⟩
    (fun _ hz _ hy => hz.2.2.2.trans hy.2.2.2.symm)

theorem whole_calibrated (s B shift : ℕ) :
    ∃ m₀ : ℕ, ∀ {σ γ : Type} [Fintype σ], Fintype.card σ = s →
      ∀ (S : Schedule) (M : Table σ γ) (cfg : Config) (N C : ℕ)
        (F : Aux (Slow S M)) {c : ℝ},
        cfg.B = B → cfg.shift = shift → m₀ ≤ cfg.start →
        Retained cfg S M → MarkerReal.Calibrated M c →
        Grid cfg N C S.geo (slow S M) F →
        Whole cfg N (extend (slow S M) S.geo F) (2*(C:ℝ)+40) := by
  obtain ⟨M₁,hM₁⟩ := room_threshold B shift
  obtain ⟨M₂,hM₂⟩ := eventually_atTop.mp (MarkerReal.eventually_ready s shift)
  refine ⟨max M₁ M₂,?_⟩
  intro σ γ _ hs S M cfg N C F c hB hshift hm ht hc g
  have hr := hM₁ cfg hB hshift ((le_max_left _ _).trans hm)
  refine whole hr g (slow_calibrated hr ?_ ht hc)
  rw [hs,hshift]
  exact fun m h => hM₂ m (((le_max_right _ _).trans hm).trans h)

#print axioms Band.table_calibrated
#print axioms short_span
#print axioms slow_calibrated
#print axioms whole_calibrated

end Through
end ForcedWord
