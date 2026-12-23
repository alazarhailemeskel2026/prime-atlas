import RealizedLabelsSampling
import RealizedLabelsOutline
import MonitorExpLateSlice
import SentinelGridStatement

/-!
# Deterministic data sufficient for the pilot construction

After the simultaneous frequency choice, the remaining job is to
construct the marked row families, establish the catalog of monitored
words on admissible histories, and check the window costs and products.
The scale at which these tests start may be enlarged after the global
dimension and row constants have been fixed. Neither the law of the
stage process nor a law on the successful sentinels occurs among these
remaining obligations.
-/

set_option autoImplicit false
open ForcedWord GeoLabel
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {ε A : ℝ} {D : Dimensions ε} {a k C H J Z : ℝ} {j N : ℕ}
  {S : Schedule} {c : Config} {σ γ : Type} [Fintype σ] {M : Table σ γ}
  {G : MatrixLabel.Schedule D.s D.c}

abbrev Uniform (D : Dimensions ε) (c : Config) (S : Schedule) (M : Table σ γ)
    (N : ℕ) (X : Draw S M N gridSize) :=
  SentinelGrid.Uniform (SentinelGrid.fromWords (records S M c N).word
    (SentinelGrid.realKey S M ratio N)) D.lower ratio c.start X

theorem visible {X : Draw S M N gridSize} (h : Uniform D c S M N X) :
    ∀ m ≥ c.start, threshold m ≤ (m:ℝ)/ratio := by
  intro m hm
  exact (h.visible m hm).1.le.trans (h.visible m hm).2

/-- The table is fixed before the grid. Signing may use all of these
data, but is required before the independent sentinel law is chosen. -/
def Interval (u : Spec D A) (S : Schedule) (j : ℕ) (c : Config)
    (N : ℕ) (H : ℝ) : Prop :=
  ∃ (γ : Type) (M : Table (Fin D.s) γ),
    M.first = j ∧ MarkerReal.Calibrated M D.c ∧
    (Retained c S M → ∀ _ : Marked D j S M c N, ∀ X : Draw S M N gridSize,
      Uniform D c S M N X →
      (∀ m ≥ c.start, ((2^S.dy:ℕ):ℝ) ≤ threshold m) →
      Through.Grid c N gridSize S.geo (slow S M) (selected S M grid_nine X) →
      Nonempty (Signing c N u.p u.q H S M (selected S M grid_nine X)))

/-- The independent table and row estimates may enlarge the initial
scale. The ratio, alphabet, first indices and cost are already fixed. -/
def Construction (D : Dimensions ε) (A : ℝ) : Prop :=
  ∀ u : Spec D A, ∃ (S : Schedule) (j : ℕ), ∀ M₀ : ℕ, ∃ t ≥ M₀,
    ∀ c : Config, c.lower = D.lower → c.α = D.α → c.B = u.B → c.shift = u.shift →
      c.start = t → c.retained = indices j S.geo S.dy →
      Early D j c.B c.shift c.start →
      ∃ H : ℝ, ∀ N, Interval u S j c N H

def Recipes (u : Spec D A) (v : Marked D j S M c N) (X : Draw S M N gridSize)
    (C H Z : ℝ) : Prop :=
  ∀ o : LinearOrder (Prefix S M N), letI := o; ∀ R : LabelTree.Realization (Levels S M N),
    ∃ (L : Type) (g : StageLaw.Outline.Recipe R L (4*C) c.start),
      v.outline.Build (MonitorExp.Late.K C) H g ∧
      v.outline.Certified c (MonitorExp.Late.K C) H g N (site N (slow S M)) (regular S M) ∧
      Paid (c:=c) u (selected S M grid_nine X) v.outline (MonitorExp.Late.K C) H Z g

/-- The constants a and k belong to the matrix estimates, C sets the
row budget, H is the deletion bound, J the balance constant and Z the
uniform window cost. -/
def Assembly (D : Dimensions ε) (A : ℝ) : Prop :=
  ∀ u : Spec D A, ∀ G : MatrixLabel.Schedule D.s D.c,
    ∀ a k : ℝ, 1 ≤ a → 0 ≤ k →
    ∃ (C H J Z : ℝ), 3080 ≤ C ∧ 0 ≤ J ∧ 0 < Z ∧
    ∃ S : Schedule, ∀ j₀ M₀ : ℕ, ∃ t ≥ M₀,
      ∀ c : Config, c.lower = D.lower → c.α = D.α → c.B = u.B → c.shift = u.shift →
        c.start = t → c.retained = indices G.first S.geo S.dy →
        Early D G.first c.B c.shift c.start →
        StageLaw.Tuned c u.p (4*C) (MonitorExp.Late.K C) H J j₀ →
        ∀ N, ∀ w : Sampled D G c N a k, Retained c S w.table →
        ∀ v : Marked D G.first S w.table c N, ∀ X : Draw S w.table N gridSize,
        Uniform D c S w.table N X →
        (∀ m ≥ c.start, ((2^S.dy:ℕ):ℝ) ≤ threshold m) →
        Through.Grid c N gridSize S.geo (slow S w.table) (selected S w.table grid_nine X) →
        Recipes u v X C H Z

theorem Recipes.signing {u : Spec D A} {v : Marked D j S M c N}
    {X : Draw S M N gridSize} {j₀ : ℕ}
    (h : Recipes u v X C H Z) (hA : 1 ≤ A) (hZ : 0 < Z)
    (ht : StageLaw.Tuned c u.p (4*C) (MonitorExp.Late.K C) H J j₀)
    (hu : Uniform D c S M N X) (hs : Sparse S M c N) :
    Nonempty (Signing c N u.p u.q (1+4*Z) S M (selected S M grid_nine X)) := by
  obtain ⟨o,ho⟩ := ordered S M N
  letI := o
  obtain ⟨R⟩ := ho
  obtain ⟨L,g,hb,hc,hp⟩ := h o R
  exact signed (R:=R) (O:=v.outline) (G:=g) u hA ht hZ hb (fun n _ => v.initial_le n)
    v.horizon (fun i _ n _ => v.indexed i n) hc (visible hu) hs hp

/-- The matrix statement to be used here has no occurrences of
signings, markers, realized alphabets or geometric labels. -/
def Frequencies (D : Dimensions ε) : Prop :=
  ∀ G : MatrixLabel.Schedule D.s D.c,
    ∃ (m₀ : ℕ) (a k : ℝ), 1 ≤ a ∧ 0 ≤ k ∧
      MatrixLabel.Supplied.{0,0} G (Fin D.s) ρ m₀ a k

theorem Assembly.construction (h : Assembly D A) (hA : 1 ≤ A)
    (hf : Frequencies D) : Construction D A := by
  intro u
  obtain ⟨G⟩ := MatrixLabel.schedule_exists D.side_pos D.c_pos
  obtain ⟨n,a,k,ha,hk,hf⟩ := hf G
  obtain ⟨C,H,J,Z,hC,hJ,hZ,S,hs⟩ := h u G a k ha hk
  obtain ⟨j₀,M₁,h₁⟩ := StageLaw.tune u.p_pos
    (by linarith only [hC] : 0 ≤ 4*C) (MonitorExp.Late.K C) H D.lower_pos hJ u.B
  refine ⟨S,G.first,?_⟩
  intro M₀
  obtain ⟨t,ht,h₂⟩ := hs j₀ (max M₀ (max n M₁))
  simp only [max_le_iff] at ht
  refine ⟨t,ht.1,?_⟩
  intro c hl hα hB hshift hstart hret he
  have htu := h₁ c hl hB (ht.2.2.trans_eq hstart.symm)
  have hwin := h₂ c hl hα hB hshift hstart hret he htu
  refine ⟨1+4*Z,?_⟩
  intro N
  obtain ⟨w⟩ := sampled hf (ht.2.1.trans_eq hstart.symm) N
  refine ⟨Unit,w.table,rfl,w.calibrated,?_⟩
  intro hr v X hX hd hg
  exact (hwin N w hr v X hX hd hg).signing hA hZ htu hX (w.sparse S hl)

#print axioms visible
#print axioms Recipes.signing
#print axioms Assembly.construction

end RealizedLabels
