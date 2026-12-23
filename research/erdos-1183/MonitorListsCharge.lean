import MonitorListsBatch
import LabelPrefixGains

/-!
# The two charge bounds at the end of a stage

A predecessor sum of at most 2^Γ allows one extra r in the exponent
for projection to the new records. The resulting individual and through
bounds have exponents Γ+3r and Γ+8r. No new draw is used in preparing
the rows which give these bounds.
-/

set_option autoImplicit false
open Finset MonitorExp LabelPrefix
open scoped Classical
noncomputable section

namespace MonitorLists

def incoming (B : ℝ) (m j : ℕ) := B + (1 + 8 * (j:ℝ)) * r m

theorem incoming_zero (B : ℝ) (m : ℕ) : incoming B m 0 = B + r m := by
  simp [incoming]

theorem incoming_succ (B : ℝ) (m j : ℕ) :
    incoming B m (j+1) = incoming B m j + 8 * r m := by
  unfold incoming
  push_cast
  ring

variable {V δ L W X β : Type} {N : ℕ} {K : Keys L V N} {F : LabelPrefix.Family K W X}
    {p : ℝ → V → δ} {j m i lim : ℕ} {C c B : ℝ}
    [Fintype X] (G : LabelPrefix.Group F)

structure Charged (B : ℝ) (m i : ℕ) (g : ℕ → V → ℝ) : Prop where
  individual : ∀ w ∈ G.R i, G.Y g w ≤ (2:ℝ) ^ (incoming B m i + 3 * r m)
  total : ∀ v, (∑ w ∈ G.through i v, G.Y g w) ≤ (2:ℝ) ^ (incoming B m i + 8 * r m)

/-- Updating the gain on this stage leaves the prior factors unchanged. -/
theorem prior_eq {g h : ℕ → V → ℝ} (hg : ∀ j < i, g j = h j) (w : F.Record i) :
    G.prior g w = G.prior h w := by
  cases i with
  | zero => simp
  | succ i =>
    rw [G.prior_succ, G.prior_succ, LabelPrefix.Group.before, LabelPrefix.Group.before,
      LabelPrefix.Group.Y, LabelPrefix.Group.Y, LabelPrefix.Group.product,
      LabelPrefix.Group.product]
    apply congrArg (· * (F.cost w)⁻¹)
    apply congrArg (· * (2:ℝ)^(-F.D (F.cut i w)))
    exact prod_congr rfl (fun j hj => by rw [hg j (mem_range.mp hj)])

/-- A concrete monitor family at the moment the rows are chosen. -/
structure Realizes (B : ℝ) (m i : ℕ) (g : ℕ → V → ℝ)
    (eligible : V → Prop) (P : MonitorLists.Family (F.Record i) V β) : Prop where
  scale : P.m = m
  R : P.R = G.R i
  anchor : ∀ w, P.anchor w = G.anchor w
  sites : ∀ w, P.sites w = G.sites eligible w
  p : ∀ w, P.p w = G.prior g w / M m (incoming B m i)

variable {G} {P : MonitorLists.Family (F.Record i) V β}
  {g h : ℕ → V → ℝ} {eligible : V → Prop} {z : V → Option Bool}

theorem Realizes.through_eq (hr : Realizes G B m i g eligible P) (v : V) :
    P.through v = G.through i v := by
  unfold MonitorLists.Family.through LabelPrefix.Group.through
  simp only [hr.R,hr.anchor]

/-- The earlier gains are fixed. At this stage only eligible sites
contribute, and the retained signs determine their factors. -/
structure Update (g h : ℕ → V → ℝ) (i : ℕ) (eligible : V → Prop)
    (c : ℝ) (s : Bool) (z : V → Option Bool) : Prop where
  prior : ∀ j < i, h j = g j
  off : ∀ v, ¬eligible v → h i v = 1
  on : ∀ v, eligible v → h i v = factor c s (z v)

variable {s : Bool}

theorem Realizes.score (hr : Realizes G B m i g eligible P)
    (hu : Update g h i eligible c s z) (w : F.Record i) :
    G.Y h w = M m (incoming B m i) * (P.p w * P.product c z s w) := by
  have ht : (∏ v ∈ G.sites eligible w, h i v) = P.product c z s w := by
    rw [MonitorLists.Family.product,hr.sites]
    exact prod_congr rfl (fun v hv => hu.on v (G.mem_sites.mp hv).2)
  have hm : 0 < M m (incoming B m i) := by unfold M; positivity
  rw [G.eligible_step h w eligible (fun v _ => hu.off v), prior_eq G hu.prior w,
    ht, hr.p]
  field_simp

theorem Realizes.charged (hr : Realizes G B m i g eligible P)
    (he : MonitorExp.Bounds C m)
    (hh : P.Success c z) (hu : Update g h i eligible c s z) :
    Charged G B m i h := by
  have hm : 0 < M m (incoming B m i) := by unfold M; positivity
  constructor
  · intro w hw
    rw [hr.score hu, ← he.atom]
    apply mul_le_mul_of_nonneg_left _ hm.le
    have hi := hh.individual s w (hr.R.symm ▸ hw)
    rwa [hr.scale] at hi
  · intro v
    rw [← hr.through_eq v, sum_congr rfl (fun w _ => hr.score hu w), ← mul_sum]
    apply le_trans _ (he.total _)
    apply mul_le_mul_of_nonneg_left _ hm.le
    have ht := hh.total s v
    rwa [hr.scale] at ht

theorem Realizes.serve [Fintype V] (hr : Realizes G B m i g eligible P)
    (he : MonitorExp.Bounds C m) (hc : -1 < c ∧ c < 1)
    (hn : P.Counts C) (hg : P.Geometry p i) (s : Bool) :
    ∃ D : Batch p i m C, ∀ z, D.Pass z → ∀ h, Update g h i eligible c s z →
      Charged G B m i h := by
  have hs := P.serve hc (hr.scale.symm ▸ he) hn hg
  rw [hr.scale] at hs
  obtain ⟨D,hD⟩ := hs
  exact ⟨D,fun z hz _ hu => hr.charged he (hD z hz) hu⟩

#print axioms Realizes.serve
end MonitorLists
