import MonitorListsDesign
import MonitorListsValid
import MonitorMergeConcrete
import RealizedLabelsOutline

/-!
# Realizing the design with constants independent of the interval

First choose one row constant for all three families. Enlarge the
lower cutoff once to absorb all eventual estimates. Neither depends
on the interval length, the matrix draw, or the label realization.
-/

set_option autoImplicit false
open Finset Filter RealizedLabels GeoLabel ForcedWord MonitorExp
open scoped Classical
noncomputable section
namespace MonitorLists

variable {ε A C H : ℝ} {D : Dimensions ε}
  {σ γ : Type} [Fintype σ] {c : Config} {N j : ℕ}
  {S : Schedule} {M : Table σ γ}

structure Rates (D : Dimensions ε) (j : ℕ) (C : ℝ) : Prop where
  big : 3080 ≤ C
  fixed : LabelPrefix.Frame.fixedRate D.s ≤ C
  early : LabelPrefix.Frame.earlyRate D.s D.matrixRate ≤ C
  full : 102/100 * D.c + 1 + 4620 ≤ C
  segment : (parameters D j).K + 1 / Real.log 2 + 6*770 ≤ C
  side : LabelPrefix.Frame.fixedRate D.s + 1 / Real.log 2 ≤ C

theorem rates (D : Dimensions ε) (j : ℕ) : ∃ C, Rates D j C := by
  have h : ∀ᶠ C : ℝ in atTop, Rates D j C := by
    filter_upwards [eventually_ge_atTop (3080:ℝ),
      eventually_ge_atTop (LabelPrefix.Frame.fixedRate D.s),
      eventually_ge_atTop (LabelPrefix.Frame.earlyRate D.s D.matrixRate),
      eventually_ge_atTop (102/100 * D.c + 1 + 4620),
      eventually_ge_atTop ((parameters D j).K + 1 / Real.log 2 + 6*770),
      eventually_ge_atTop (LabelPrefix.Frame.fixedRate D.s + 1 / Real.log 2)]
      with C h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact h.exists

structure Space (C : ℝ) (t : ℕ) : Prop where
  room : ∀ m ≥ t, MonitorExp.Bounds C m
  poly : ∀ m ≥ t, (LabelPrefix.poly m:ℝ) ≤ (2:ℝ) ^ r m

theorem space_after (C : ℝ) (hC : 3080 ≤ C) :
    ∃ t : ℕ, ∀ n ≥ t, Space C n := by
  obtain ⟨t,h⟩ := eventually_atTop.mp
    ((MonitorExp.bounds (C := C) (by linarith only [hC])).and precursor)
  exact ⟨t,fun _ hn => ⟨fun _ hm => (h _ (hn.trans hm)).1,fun _ hm => (h _ (hn.trans hm)).2⟩⟩

variable [LinearOrder (Prefix S M N)]

abbrev RowDesign (u : Spec D A) (v : Marked D j S M c N)
    (R : LabelTree.Realization (Levels S M N)) (C H : ℝ) :=
  Design (records S M c N) (keys S M N) (keys_slow S M c N)
    v.first (charge S M c N) (parameters D j) v.rows (adjusted u.p u.q)
      C H R.p v.outline.last

theorem row_design (u : Spec D A) (v : Marked D j S M c N)
    (R : LabelTree.Realization (Levels S M N))
    (hC : Rates D j C) (hc : Space C c.start)
    (he : Early D j c.B c.shift c.start)
    (ht : StageRaw.LateThreshold (Late.K C) H c.start)
    (hcal : MarkerReal.Calibrated M D.c) (hs : Fintype.card σ = D.s)
    (ret : Retained c S M) : RowDesign u v R C H := by
  have hv : Late.Volume (keys S M N) := Late.volume_of_modulus rfl
  have hp : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 3080).trans hC.big
  have hu := nested S M c N
  have hm := meaning S M c N
  have ha : Classes.Actual (records S M c N) M := fun _ _ => rfl
  have htiny : adjusted u.p u.q < 1 :=
    (adjusted_tiny u.tiny u.strong.q_pos u.q_lt).trans (by norm_num)
  refine ⟨(v.covered le_rfl).le,hp,ht,
    fun m hh => hc.room m (mem_Ico.mp hh).1,?_,?_⟩
  · intro m hh
    have h₀ : c.start ≤ m := (mem_Ico.mp hh).1
    have h := he.ready.ready m h₀
    have her : MarkerReal.error D.s m ≤ r m := by
      unfold r
      rw [show (0.975:ℝ) = 975/1000 by norm_num]
      exact he.ready.tiny m h₀
    exact valid_at (keys_slow S M c N) R hu hm ret ha (sized hcal hs)
      v.slowCounts v.result (ht.large.trans h₀) h₀ h.error her h.edge.high h.cover hv
      (by rw [hs]; exact hC.fixed) (by rw [hs]; exact hC.early)
      hC.full hC.big (bias_pos u) htiny (hc.room m h₀) (hc.poly m h₀)
  · exact MonitorMerge.realized_segments (records S M c N) (keys S M N)
      (keys_slow S M c N) R v.rows _ v.segments hu hm ret hv
      (fun m hh => (he.ready.ready m (mem_Ico.mp hh).1).large)
      (fun _ hh => (mem_Ico.mp hh).1)
      (fun m hh => (he.ready.ready m (mem_Ico.mp hh).1).edge.high)
      (fun m hh => (he.ready.ready m (mem_Ico.mp hh).1).cover)
      hC.segment (by rw [hs]; exact hC.side)

#print axioms rates
#print axioms space_after
#print axioms row_design
end MonitorLists
