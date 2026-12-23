import RealizedLabelsInput
import RealizedLabelsRead
import LabelHeavy
import ForcedWordSlow
import SentinelGridRealized

/-!
# Uniform choice of the finite coordinate data

The first index choices and numerical cutoffs are fixed independently
of the experiment length. For each interval the table and the realized
word set may then vary. The conclusion uses one and the same auxiliary
draw for the window frequency estimates and the actual sentinel input.
-/

set_option autoImplicit false
open GeoLabel ForcedWord Filter
open scoped Classical Topology
noncomputable section

namespace RealizedLabels

theorem schedule_after (J D : ℕ) : ∃ S : Schedule, J ≤ S.geo ∧ S.dy = D := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (index_atTop.eventually eventually_large)
  exact ⟨⟨max J N, D, fun j hj => hN j ((le_max_right _ _).trans hj)⟩, le_max_left _ _, rfl⟩

variable {σ : Type} [Fintype σ]
  {A L : ℝ} {C n : ℕ} {p : LocalDeletion.Marker.Data.Constants}

/-- All three rates are uniform over the choices of the matrix and
auxiliary frequencies and the finite interval. -/
theorem counts_after (S : Schedule) (B shift : ℕ) (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    ∃ M₀ : ℕ, ∀ c : Config, c.B = B → c.shift = shift → c.lower = r →
      M₀ ≤ c.start → ∀ {γ : Type} (M : Table σ γ) (N C : ℕ) (F : Aux (Slow S M)) {a : ℝ},
        Retained c S M → Through.Grid c N C S.geo (slow S M) F →
        MarkerReal.Calibrated M a →
        Multiplicity c N (site N (enlarged S M F)) ∧
        Through.Whole c N (enlarged S M F) (incidenceRate C) ∧
        Through.Heavy c N (slow S M) (enlarged S M F) q := by
  obtain ⟨M₁,h₁⟩ := multiplicity_after B S.geo
  obtain ⟨M₂,h₂⟩ := Through.whole_calibrated (Fintype.card σ) B shift
  obtain ⟨M₃,h₃⟩ := LabelHeavy.heavy_after (Fintype.card σ) hr hq
  refine ⟨max M₁ (max M₂ M₃), ?_⟩
  intro c hB hs hl hm γ M N C F a ht hg hw
  have hm' := (le_max_right _ _).trans hm
  exact ⟨h₁ c hB ((le_max_left _ _).trans hm) S M F rfl N,
    h₂ rfl S M c N C F hB hs ((le_max_left _ _).trans hm') ht hw hg,
    h₃ rfl S M c N C F hl ((le_max_right _ _).trans hm') ht hg⟩

/-- One cutoff for all finite experiments, including all later choices
of normalized matrix frequencies. The resulting geometric hypotheses
are the inputs of RealizedLabels.input. -/
theorem choice (S : Schedule) (B shift : ℕ) {q : ℝ} (hq : 0 < q)
    (hC : 9 ≤ C) (hL : 8 ≤ L) (hCL : 4*L ≤ C)
    (hb : 10000 * SentinelGrid.completionRate (Fintype.card σ) A ≤ L)
    (hp : p.c ≤ 1/100000000) :
    ∃ M₀ : ℕ, ∀ c : Config, c.B = B → c.shift = shift → c.lower = p.b*p.c →
      M₀ ≤ c.start → ∀ {γ : Type} (M : Table σ γ), M.Sized A → Retained c S M →
      MarkerReal.Calibrated M p.c → ∀ {N : ℕ},
      ∀ {W H : Type} [Fintype W] [DecidableEq (Sites N (slow S M))]
      {R : W → LocalDeletion.Marker.Data.Word (Sites N (slow S M)) H}
      {b : ℕ → H → ℝ}, LocalDeletion.Marker.Data.Words R b p c.start →
      ∃ X : Draw S M N C,
        SentinelGrid.Uniform (SentinelGrid.fromWords R (SentinelGrid.realKey S M L N))
          (p.b*p.c) L c.start X ∧
        (∀ m ≥ c.start, ((2^S.dy:ℕ):ℝ) ≤ threshold m) ∧
        Through.Grid c N C S.geo (slow S M) (selected S M hC X) ∧
        Multiplicity c N (site N (enlarged S M (selected S M hC X))) ∧
        Through.Whole c N (enlarged S M (selected S M hC X)) (incidenceRate C) ∧
        Through.Heavy c N (slow S M) (enlarged S M (selected S M hC X)) q := by
  obtain ⟨M₁,h₁⟩ := counts_after (σ:=σ) S B shift _ _ (mul_pos p.hb p.hc) hq
  obtain ⟨M₂,h₂⟩ := dyadic_after S.dy
  obtain ⟨M₃,h₃⟩ := SentinelGrid.realized_grid (p:=p) σ hL hCL hb hp
  refine ⟨max (max M₁ M₂) M₃, ?_⟩
  intro c hB hs hl hm γ M hM ht hw N W H _ _ R b hr
  simp only [max_le_iff] at hm
  obtain ⟨⟨hm₁,hm₂⟩,hm₃⟩ := hm
  obtain ⟨X,hX⟩ := h₃ c.start hm₃ S M hM hr
  have hg := selected_grid S M hC X ht
  exact ⟨X,hX,fun m h => h₂ m (hm₂.trans h), hg, h₁ c hB hs hl hm₁ M N C _ ht hg hw⟩

#print axioms schedule_after
#print axioms counts_after
#print axioms choice

end RealizedLabels
