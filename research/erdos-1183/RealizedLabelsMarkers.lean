import RealizedLabelsParameters
import MarkerRealConclusion
import MonitorMergeCatalog
import GeoLabelMatrixLow

/-!
# A single family of marked intervals

All possible runs in a finite experiment occur in one box. The scale
and charging constants are fixed in advance. The upper progressions,
their eligible sides and the auxiliary grid will use the very same
set of words, class prices, and omission rule.
-/

set_option autoImplicit false
open GeoLabel ForcedWord Filter
open scoped Classical Topology
noncomputable section

namespace RealizedLabels

variable {ε : ℝ} {D : Dimensions ε} {j B shift t N : ℕ}

def parameters (D : Dimensions ε) (j : ℕ) : LocalDeletion.Marker.Data.Constants :=
  ⟨b,D.c,MarkerReal.required D.s j D.c,b_pos,D.c_pos,
    (MarkerReal.required_pos D.s j D.c_pos).le⟩

/-- Numerical data that are fixed before taking any interval. -/
structure Early (D : Dimensions ε) (j B shift t : ℕ) : Prop where
  ready : MarkerReal.Threshold (parameters D j) δ ratio D.s shift B t
  length : 2 ≤ D.lower*t

theorem early_after (D : Dimensions ε) (j B shift : ℕ) :
    ∃ m₀ : ℕ, ∀ t ≥ m₀, Early D j B shift t := by
  have hδ : 0 < δ := by norm_num [δ]
  have h := MarkerReal.eventually_threshold (parameters D j) hδ ratio D.s shift B
  apply eventually_atTop.mp
  filter_upwards [h,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/D.lower))] with t ht h₂
  exact ⟨ht, (div_le_iff₀' D.lower_pos).mp h₂⟩

variable {σ γ : Type} [Fintype σ]
  (S : Schedule) (M : Table σ γ) (c : Config)

abbrev records (N : ℕ) :=
  MarkerReal.actual S M c N c.start ratio (MonitorMerge.box N)

theorem records_complete (N : ℕ) : MonitorMerge.Complete (records S M c N) :=
  MonitorMerge.complete_of_box _ rfl

abbrev charge (N : ℕ) :=
  (records S M c N).account (MarkerReal.B M c)

structure Marked (D : Dimensions ε) (j : ℕ)
    (S : Schedule) (M : Table σ γ) (c : Config) (N : ℕ) where
  first : Sites N (slow S M) → ℕ
  rows : ∀ i, ↥((records S M c N).piece i).keep → Fin ((records S M c N).piece i).M
  result : LocalDeletion.Marker.Data.Conclusion
    (records S M c N).word (records S M c N).piece (charge S M c N)
    (records S M c N).exceptional (parameters D j) δ ratio (MarkerReal.error D.s)
    c.start first rows
  cyclic : ∀ i k, (rows i k).val = (LocalDeletion.Partition.Cyclic.order
    ((records S M c N).piece i).label ((records S M c N).position i) k).val %
      ((records S M c N).piece i).M
  slowCounts : LocalDeletion.Marker.Data.Slow (records S M c N).word (charge S M c N)
    (records S M c N).exceptional (parameters D j) ratio (MarkerReal.error D.s) c.start
  segments : LocalDeletion.Marker.Data.Segments (records S M c N).piece (parameters D j) c.start

variable {S M c}

theorem sized (hm : MarkerReal.Calibrated M D.c) (hs : Fintype.card σ = D.s) :
    M.Sized D.matrixRate := by
  have he := hm.size
  rw [hs] at he
  refine ⟨D.matrixRate_pos.le,?_⟩
  intro i hi
  have hq : (0:ℝ) < (M.scale i).Q := by exact_mod_cast (M.scale i).qpos
  unfold Dimensions.matrixRate
  rw [div_mul_eq_mul_div]
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hq).mpr (he i hi).2

theorem marked (h : Early D j c.B c.shift c.start)
    (hr : Retained c S M) (hm : MarkerReal.Calibrated M D.c)
    (hl : c.lower = D.lower) (hj : M.first = j) (hs : Fintype.card σ = D.s) (N : ℕ) :
    Nonempty (Marked D j S M c N) := by
  let E := records S M c N
  have hx : MarkerReal.Compatible S M N E :=
    MarkerReal.actual_compatible S M c N c.start ratio (MonitorMerge.box N)
  have hb : (parameters D j).b * (parameters D j).c = E.c.lower := hl.symm
  have hk : MarkerReal.required (Fintype.card σ) M.first (parameters D j).c ≤
      (parameters D j).K := by
    rw [hs,hj]
    exact le_rfl
  have hr₁ : 1 ≤ E.ratio := (by norm_num : (1:ℝ) ≤ 8).trans ratio_large
  have ht : MarkerReal.Threshold (parameters D j) δ E.ratio (Fintype.card σ) E.c.shift
      E.c.B E.M := by rw [hs]; exact h.ready
  have hb' : ∀ m ≥ E.M, E.Tally (MarkerReal.B M E.c) (parameters D j)
      (MarkerReal.error D.s) m := by
    rw [← hs]
    exact hx.tally hm hr hk hr₁ ht
  obtain ⟨J,f,hJ,hf⟩ := E.assign hb hb' h.ready.scale
  exact ⟨⟨J,f,hJ,hf,E.slow_counts hb hb',E.segment_counts hb hb'⟩⟩

theorem Marked.words (v : Marked D j S M c N) (h : Early D j c.B c.shift c.start) :
    LocalDeletion.Marker.Data.Words (records S M c N).word (charge S M c N)
      (parameters D j) c.start :=
  v.slowCounts.words h.ready.tiny

#print axioms early_after
#print axioms records_complete
#print axioms sized
#print axioms marked
#print axioms Marked.words

end RealizedLabels
