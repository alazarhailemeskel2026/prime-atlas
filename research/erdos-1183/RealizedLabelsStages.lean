import RealizedLabelsData
import LabelTreeMatches
import StageLawSample

/-!
# The signing for a realized pilot

The stage tables are constructed before either the stage law or the
sentinel law is evaluated. The remaining product test is pointwise on
admissible histories. The estimate on discarded starts, the incidence
estimate and that product test all refer to one common schedule on
the actual letters. The same chart and law work for every window.
-/

set_option autoImplicit false
open GeoLabel ForcedWord Finset
open Erdos1183.CubicLabel Erdos1183.CubicLabel.Supply
open StageLaw (Outline)
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {ε A : ℝ} {D : Dimensions ε}
  {σ γ L : Type} [Fintype σ] {c : Config} {N j₀ : ℕ} {C K H J Z : ℝ}
  {S : Schedule} {M : Table σ γ} {F : Aux (Slow S M)}

def Sparse (S : Schedule) (M : Table σ γ) (c : Config) (N : ℕ) : Prop :=
  ∀ {x m d k}, WindowAt c N x m d k → (k:ℝ) < c.lower*m →
    ((univ.filter fun i => ¬starts S M x m d k i).card:ℝ) * 2^k ≤ d

abbrev Prefix (S : Schedule) (M : Table σ γ) (N : ℕ) :=
  StageSites N (slow S M)

abbrev Levels (S : Schedule) (M : Table σ γ) (N : ℕ) :=
  LabelTree.levels (LabelTree.projected S M (Prod.fst : Prefix S M N → Sites N (slow S M)))

variable [LinearOrder (Prefix S M N)]
  {R : LabelTree.Realization (Levels S M N)}
  {O : Outline (Prefix S M N)}
  {G : StageLaw.Outline.Recipe R L C c.start}

/-- The product bound on a history only has to hold on the event
that every position of the rectangle was signed in time. -/
def Paid (u : Spec D A) (F : Aux (Slow S M)) (O : Outline (Prefix S M N))
    (K H Z : ℝ) (G : StageLaw.Outline.Recipe R L C c.start) : Prop :=
  ∀ a, O.Built K H G a → ∀ {x m d k}, WindowAt c N x m d k →
    ∃ supply : Fin d → Prop,
      WindowMoment.CostBound ((tests S M F u c N x m d k supply).price (t:=m^2)) Z ∧
      ∀ w, O.Admitted a w → (∀ n < N, (O.program a).Route w n) →
        (O.program a).Clear m (StageLaw.rectangle x d k) w →
        ∀ b, (tests S M F u c N x m d k supply).Monitored (O.program a).stages
          (fun i l j => MonitorLists.factor (1-2*adjusted u.p u.q) b
            ((O.program a).read j (x+i.val+l.val*d) w))

/-- The incidence constant Z need only be positive and uniform in
the interval length. The pilot level may then be raised to 1+4Z. -/
theorem signed (u : Spec D A) (hA : 1 ≤ A)
    (ht : StageLaw.Tuned c u.p C K H J j₀) (hZ : 0 < Z)
    (hb : O.Build K H G) (hf : ∀ n < N, O.first n ≤ O.last)
    (hlast : N ≤ 2^O.last)
    (hi : ∀ j ≤ O.last, ∀ n < N,
      O.index j n = stage N (slow S M) modulus (fun l => Erdos1183.CubicLabel.mesh (modulus l)) j n)
    (hc : O.Certified c K H G N (site N (slow S M)) (regular S M))
    (hv : ∀ m ≥ c.start, threshold m ≤ (m:ℝ)/ratio)
    (hr : Sparse S M c N) (hp : Paid (c:=c) u F O K H Z G) :
    Nonempty (Signing c N u.p u.q (1+4*Z) S M F) := by
  obtain ⟨a,ha,μ,hμ,hroute,hcatalog,htail⟩ := hb.sample ht hf hc
  have hs := ha.standards ht.block
  refine ⟨⟨_,μ,(O.program a).signs,htail,?_⟩⟩
  intro θ hq hθ Y ν ξ hcal hsup b m d k hm hd hk hk' x hx hfit ho
  have hw : WindowAt c N x m d k := ⟨hm, hd, hk, hk', hx, hfit, ho⟩
  obtain ⟨supply,hcost,hmon⟩ := hp a ha hw
  have hmatches := tests_match S M F u hw (hv m hm) supply
  have hcompat := R.matches_rectangle (O.program a) hmatches ht.cost hm
    (fun j hj => hi j (Nat.le_of_lt_succ (mem_range.mp (show j ∈ range (O.last+1) from hj)))) hd.step_pos
    ((by decide : 0 < 3).trans_le hk)
  have hstrong : Strong u.p θ.p A := by rw [hq]; exact u.strong
  have hlo : θ.p < u.p := by rw [hq]; exact u.q_lt
  have hsame : adjusted u.p u.q = adjusted u.p θ.p := by rw [hq]
  have hlast' : m < 2^O.last := hw.scale_lt.trans_le hlast
  have hcover : ∀ j, 2^j ≤ m → j ∈ (O.program a).stages := by
    intro j hj
    change j ∈ range (O.last+1)
    apply mem_range.mpr
    by_contra! hn
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : O.last ≤ j)).trans hj)) hlast'
  refine ⟨(O.program a).localWindow (tests S M F u c N x m d k supply) hs.laws hμ hroute
    ht.cost hm hcompat (ht.sentinel m hm k hw.le) hs.bounds (ht.array m hm)
    hfit hd hk' hcal (site N (enlarged S M F)) hsup hm u.tiny hstrong.q_pos hlo
    hsame (fun _ _ => rfl) hstrong hA hcatalog (fun _ h => h) ho (hr hw)
    hmatches.geometry (tests_scales S M F u c N x m d k supply) (ht.large.trans hm)
    hcover hZ hcost hθ b ?_⟩
  intro w hw' hclear
  rw [← hsame]
  exact hmon w (StageLaw.Outline.admitted (F:=O) (A:=a) hμ hw') (hroute w hw') hclear b

#print axioms signed

end RealizedLabels
