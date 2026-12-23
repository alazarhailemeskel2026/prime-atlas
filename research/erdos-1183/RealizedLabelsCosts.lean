import RealizedLabelsAssembly
import IncidenceUniform

/-!
# Uniform cost for every realized window

The matrix controls, the regularity test and the upper labels use the
same positions. The cutoff is independent of the interval, table,
marker assignment and grid. The budget applies to any later choice
of the supply predicate, so this estimate can be joined directly to
the products on a realized history.
-/

set_option autoImplicit false
open ForcedWord GeoLabel
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {ε A : ℝ} {D : Dimensions ε}
  {σ γ : Type} [Fintype σ] {N : ℕ} {c : Config} {S : Schedule} {M : Table σ γ}
  {X : Draw S M N gridSize} {Z : ℝ}

def unitCost (u : Spec D A) := 4*(adjusted u.p u.q)⁻¹ + 1

theorem unitCost_pos (u : Spec D A) : 0 < unitCost u := by
  have := bias_pos u
  unfold unitCost
  positivity

def Priced (u : Spec D A) (c : Config) (S : Schedule) (M : Table σ γ)
    (N : ℕ) (X : Draw S M N gridSize) (Z : ℝ) : Prop :=
  ∀ {x m d k}, WindowAt c N x m d k → ∀ supply : Fin d → Prop,
    WindowMoment.CostBound (t:=m^2)
      (tests S M (selected S M grid_nine X) u c N x m d k supply).price Z

theorem Priced.mono {u : Spec D A} (h : Priced u c S M N X Z) {Y : ℝ} (h' : Z ≤ Y) :
    Priced u c S M N X Y := by
  intro x m d k hw v p j
  exact (h hw v p j).trans (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))

theorem priced_after (u : Spec D A) (G : MatrixLabel.Schedule D.s D.c) (K : ℝ) :
    ∃ M₀ : ℕ, ∀ c : Config, c.lower = D.lower → c.α = D.α → c.B = u.B →
      c.shift = u.shift → M₀ ≤ c.start →
      ∀ N a, ∀ w : Sampled D G c N a K, ∀ S (X : Draw S w.table N gridSize),
        Uniform D c S w.table N X →
        (∀ m ≥ c.start, ((2^S.dy:ℕ):ℝ) ≤ threshold m) →
        Priced u c S w.table N X (unitCost u) := by
  obtain ⟨M₀,h₀⟩ := Incidence.choose_scale D.lower_pos G u.B u.shift K (adjusted u.p u.q)
  refine ⟨M₀,?_⟩
  intro c hl hα hB hs ht N a w S X hu hdy x m d k hw supply
  have hρ : adjusted u.p u.q ≤ 1 :=
    (adjusted_tiny u.tiny u.strong.q_pos u.q_lt).le.trans (by norm_num)
  have hα' : c.α ≤ 1/100000 := hα.le.trans D.α_lt.le
  have hz : Incidence.Scale c.lower (Incidence.coefficient G c.B c.shift K
      (adjusted u.p u.q)) m := by
    rw [hl,hB,hs]
    exact h₀ m (ht.trans hw.start)
  have hc : 3*c.lower ≤ D.c := by
    rw [hl]
    unfold Dimensions.lower b ρ
    linarith only [D.c_pos]
  have hm : m < N+1 := hw.scale_lt.trans (Nat.lt_succ_self _)
  exact Incidence.cost_of_uniform (σ:=Fin D.s) (γ:=Unit) (hC:=grid_nine)
    (hL:=Nat.succ_pos N) (G:=G) (w:=w.draw) (mark:=fun _ _ _ _ => ())
    (S:=S) (E:=records S w.table c N) (X:=X) (x₀:=x) (k:=k) (L₀:=ratio)
    (bias_pos u) hρ (starts S w.table x m d k) supply hz
    (records_complete S w.table c N) rfl rfl rfl hα' (Fintype.card_fin _)
    D.side_pos hc hw.start hm hw.step ((by decide : 2 ≤ 3).trans hw.three)
    hw.short hw.fit (fun _ h => h) (fun i _ => hw.ordinary _ i.isLt)
    (w.valid m hw.start hm).pair hl hu hw.start (hdy m hw.start)

variable [LinearOrder (Prefix S M N)]
  {R : LabelTree.Realization (Levels S M N)}
  {O : StageLaw.Outline (Prefix S M N)}
  {L : Type} {C K H : ℝ} {g : StageLaw.Outline.Recipe R L C c.start}

theorem Priced.paid {u : Spec D A} (h : Priced u c S M N X Z)
    (hmon : ∀ a, O.Built K H g a → ∀ {x m d k}, WindowAt c N x m d k →
      ∃ supply : Fin d → Prop,
        ∀ w, O.Admitted a w → (∀ n < N, (O.program a).Route w n) →
          (O.program a).Clear m (StageLaw.rectangle x d k) w →
          ∀ b, (tests S M (selected S M grid_nine X) u c N x m d k supply).Monitored
            (O.program a).stages (fun i l j => MonitorLists.factor (1-2*adjusted u.p u.q) b
              ((O.program a).read j (x+i.val+l.val*d) w))) :
    Paid (c:=c) u (selected S M grid_nine X) O K H Z g := by
  intro a ha x m d k hw
  obtain ⟨v,hv⟩ := hmon a ha hw
  exact ⟨v,h hw v,hv⟩

#print axioms unitCost_pos
#print axioms Priced.mono
#print axioms priced_after
#print axioms Priced.paid

end RealizedLabels
