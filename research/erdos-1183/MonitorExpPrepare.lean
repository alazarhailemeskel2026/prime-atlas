import MonitorExpLateRecords
import MonitorExpLate
import LabelPrefixGains
import CubicLabelHorizon

/-!
# Supplying the late trigger from a sequence of monitored scores

For moduli with total volume at most 770·2^i bits, the divisor
correction costs at most 3080·2^i bits. A record from the selected
class triggers precisely when its actual prefix product exceeds the
threshold. The witness itself contributes no multiplicity.
-/

set_option autoImplicit false
open Finset StageRaw Real LabelPrefix Erdos1183.CubicLabel
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {L V W X β : Type} [LinearOrder V] [Fintype X]
  {N i m j : ℕ} {k : Keys L V N} {F : Family k W X}
  {p : ℝ → V → β} {C E : ℝ}

def Volume (k : Keys L V N) : Prop :=
  ∀ i : ℕ, (∑ j ∈ Icc 1 i, logb 2 (k.Q j)) ≤ 770 * (2:ℝ)^i

omit [LinearOrder V] in
theorem volume_of_modulus (hq : k.Q = Supply.modulus) : Volume k := by
  intro i
  rw [hq]
  exact Supply.volume_high i

omit [LinearOrder V] in
theorem penalty_le (hv : Volume k) (hC : 3080 ≤ C) (w : F.Record j) :
    F.D w ≤ C * (2:ℝ)^j := by
  have hd (l : ℕ) (_ : l ∈ Icc 1 j) : F.divisor w l ∈ (k.Q l).divisors :=
    Nat.mem_divisors.mpr ⟨level_dvd _ _,(k.valid _).sq.ne_zero⟩
  have h := (cumulative_bounds (Icc 1 j) (fun l _ => k.valid l) hd).2
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_right hC (show (0:ℝ) ≤ (2:ℝ)^j by positivity)
  linarith only [hv j,h']

variable (G : LabelPrefix.Group F) (f : ℕ → V → ℝ)

/-- Data known before the test signs are drawn. -/
structure Ready (G : LabelPrefix.Group F) (f : ℕ → V → ℝ) (B : ℝ) (p : ℝ → V → β)
    (C : ℝ) (m i j : ℕ) : Prop where
  cutoff : 2 ^ 250 ≤ m
  cap : 3080 ≤ C
  pivot : j ≤ triggerEnd m
  stage : lateStage m = i
  volume : Volume k
  short : G.Short m
  located : ∀ w ∈ G.R i, ∀ v ∈ G.anchor w, ∀ u ∈ G.anchor w,
    p (2 * (m:ℝ) ^ (1.001:ℝ)) v = p (2 * (m:ℝ) ^ (1.001:ℝ)) u
  positive : ∀ r v, 0 < f r v
  total : ∀ v, (∑ w ∈ G.through j v, G.Y f w) ≤ (2:ℝ) ^ throughExponent B m j

variable {G f} {B : ℝ}

def prepare (h : Ready G f B p C m i j) (eligible : V → Prop) : Input p C m i j G where
  B := B
  Y := G.Y f
  D := F.D
  eligible := eligible
  scale := (rounded h.cutoff h.pivot h.stage).1
  const := (by norm_num : (0:ℝ) ≤ 3080).trans h.cap
  earlier := (rounded h.cutoff h.pivot h.stage).2.1
  j_bound := (rounded h.cutoff h.pivot h.stage).2.2.1
  i_bound := (rounded h.cutoff h.pivot h.stage).2.2.2
  volume := (h.volume i).trans (mul_le_mul_of_nonneg_right
    ((by norm_num : (770:ℝ) ≤ 3080).trans h.cap) (by positivity))
  short := h.short
  located := h.located
  positive := fun w _ => (G.Y_pos f h.positive w).le
  penalty := fun w _ => penalty_le h.volume h.cap w
  total := h.total

omit [LinearOrder V] in
theorem fires_iff (h : Ready G f B p C m i j) (eligible : V → Prop) (a : X) :
    (prepare h eligible).fires (F.cut j (F.read i a)) ↔
      cutoff B m < G.product f (F.read j a) := by
  rw [F.cut_read (prepare h eligible).earlier,← G.recover]
  rfl

theorem read_tested (h : Ready G f B p C m i j) (eligible : V → Prop) {a : X}
    (ha : G.select (F.base a)) (he : (prepare h eligible).enough E (F.read i a))
    (ht : cutoff B m < G.product f (F.read j a)) :
    G.sites eligible (F.read i a) ∈ ((prepare h eligible).packet E).tests := by
  exact (prepare h eligible).tested (by rw [G.mem_R,F.root_read]; exact ha)
    he ((fires_iff h eligible a).mpr ht)

#print axioms volume_of_modulus
#print axioms penalty_le
#print axioms prepare
#print axioms read_tested

end MonitorExp.Late
