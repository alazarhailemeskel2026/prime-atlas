import MonitorListsCharge
import LabelPrefixMonitor

/-!
# Preparing one conditional stage

The row choice can use an arbitrary continuation of the observed history.
The resulting bounds apply simultaneously to every continuation producing
the prescribed factors at the current stage and passing the rows.
-/

set_option autoImplicit false
open Finset MonitorExp
open scoped Classical
noncomputable section
namespace MonitorLists

variable {V δ L W X β : Type} {N : ℕ} {K : LabelPrefix.Keys L V N}
    {F : LabelPrefix.Family K W X} [Fintype X]
    {p : ℝ → V → δ} {m i lim : ℕ} {C c B : ℝ}
    (G : LabelPrefix.Group F)

/-- Counts and geometry independent of the stage draws. -/
structure Fixed (p : ℝ → V → δ) (i m : ℕ) (C : ℝ) (cls : V → β) (lim : ℕ) : Prop where
  short : G.Short m
  classes : G.Four cls i lim
  distinct : ∀ w ∈ G.R i, Set.InjOn cls (G.anchor w)
  lim_bound : (lim : ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ) ^ (0.8:ℝ))
  volume_bound : ∀ v, ((G.through i v).card : ℝ) ≤ volume C m
  full : ∀ Q : Finset V, Q.card = 4 →
    ((G.R i).filter (fun w => Q ⊆ G.anchor w)).card ≤ fourCount C m
  block : ∀ w ∈ G.R i, ∀ u ∈ G.anchor w, ∀ v ∈ G.anchor w,
    p (2 * (m:ℝ) ^ (1.001:ℝ)) u = p (2 * (m:ℝ) ^ (1.001:ℝ)) v
  sep : (m:ℝ) ^ (0.76:ℝ) / 2 ≤ (2^i : ℕ) ∨
    ∀ u v : V, p ((m:ℝ) ^ (0.80:ℝ) / 4) u = p ((m:ℝ) ^ (0.80:ℝ) / 4) v →
      cls u = cls v

variable {G} {g : ℕ → V → ℝ} {cls : V → β}

/-- Only the immediately preceding sum is needed. -/
theorem prepare [Fintype W] (hd : F.Distinct) (hs : G.Short m)
    (h0 : ∀ u, ((G.initial u).card : ℝ) ≤ (2:ℝ) ^ (B + r m))
    (hp : (LabelPrefix.poly m : ℝ) ≤ (2:ℝ) ^ r m)
    (hg : ∀ j v, 0 < g j v)
    (prev : ∀ j, i = j + 1 → Charged G B m j g) :
    G.Incoming g i (incoming B m i) (r m) := by
  cases i with
  | zero =>
    rw [incoming_zero]
    exact G.incoming_zero g (by unfold r; positivity) h0
  | succ i =>
    rw [incoming_succ]
    exact G.incoming_succ g hd hs hp hg (prev i rfl).total

theorem Fixed.step [Fintype V] (H : Fixed G p i m C cls lim)
    (he : MonitorExp.Bounds C m) (hc : -1 < c ∧ c < 1)
    (hp : G.Incoming g i (incoming B m i) (r m)) (eligible : V → Prop) (s : Bool) :
    ∃ D : Batch p i m C, ∀ z, D.Pass z → ∀ h, Update g h i eligible c s z →
      Charged G B m i h := by
  let P := G.monitor g eligible cls H.short hp H.distinct H.classes
  have hr : Realizes G B m i g eligible P :=
    ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have hn : P.Counts C := by
    refine ⟨H.volume_bound,H.lim_bound,?_⟩
    intro Q hQ
    apply le_trans _ (H.full Q hQ)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨hw,hu⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw,hu.trans (G.sites_sub eligible w)⟩
  exact hr.serve he hc hn ⟨H.block,H.sep⟩ s

#print axioms prepare
#print axioms Fixed.step
end MonitorLists
