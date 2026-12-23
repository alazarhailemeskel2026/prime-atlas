import MonitorListsGeometry
import MonitorExpDefs

/-!
# A fully costed choice of monitors for a single class

The same finite batch of tests serves every assignment of the present
outputs. Its guarantees are stated per site and per prescribed four sites
so that classes can be combined by taking finite unions.
-/

set_option autoImplicit false
open Finset MonitorMerge MonitorExp
open scoped Classical
noncomputable section
namespace MonitorLists
variable {V δ : Type}

def classCount (C : ℝ) (m : ℕ) := (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ))
def fourCount (C : ℝ) (m : ℕ) := (2:ℝ) ^ (C * (m:ℝ) ^ (0.30:ℝ))
def volume (C : ℝ) (m : ℕ) := (2:ℝ) ^ (C * m)
def sheetCost (C : ℝ) (m : ℕ) :=
  m * volume C m * (m * (2 * (volume C m + 1) * (32/H m)^t m))

structure Batch (p : ℝ → V → δ) (j m : ℕ) (C : ℝ) where
  ordinary : Finset (Test V)
  sheets : Finset (Test V)
  nonempty : ∀ r ∈ ordinary ∪ sheets, r.sites.Nonempty
  block : ∀ r ∈ ordinary ∪ sheets, Local p m r
  small : ∀ r ∈ ordinary, r.sites.card ≤ m
  big : ∀ r ∈ sheets, r.sites.card ≤ m^3
  separated : ∀ r ∈ ordinary ∪ sheets, StageRaw.SeparatedAt p (2^j) m r.sites
  four : ∀ Q : Finset V, Q.card = 4 →
    ((ordinary.filter fun r => Q ⊆ r.sites).card : ℝ) ≤ fourCount C m
  cost : ∀ v, (∑ r ∈ ordinary with v ∈ r.sites, 1 / r.cap) ≤ 1 / A m
  lists : ∀ v, (∑ r ∈ sheets with v ∈ r.sites, 1 / r.cap) ≤ sheetCost C m

variable {p : ℝ → V → δ} {j m : ℕ} {C c : ℝ}

def Batch.Pass (B : Batch p j m C) (z : V → Option Bool) :=
  PassAll B.ordinary z ∧ PassAll B.sheets z

namespace Family
variable {α β : Type} (P : Family α V β)

structure Counts (C : ℝ) : Prop where
  anchors : ∀ v, ((P.through v).card : ℝ) ≤ volume C P.m
  classes : (P.lim : ℝ) ≤ (2:ℝ) ^ (C * (P.m:ℝ) ^ (0.8:ℝ))
  sites : ∀ B : Finset V, B.card = 4 →
    ((P.R.filter fun w => B ⊆ P.sites w).card : ℝ) ≤ fourCount C P.m

theorem make_plans (he : MonitorExp.Bounds C P.m) (hn : P.Counts C) :
    Nonempty (P.Plans (t P.m) (A P.m) (H P.m)) := by
  have ht : 0 < t P.m := pow_pos he.one _
  apply P.plans ht he.individual he.threshold
  push_cast
  apply le_trans _ he.blocked
  have ha : 0 ≤ A P.m := zero_le_one.trans he.individual
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn.classes (by positivity))) ha

variable [Fintype V]

def batch (hc : -1 < c ∧ c < 1)
    (he : MonitorExp.Bounds C P.m) (hn : P.Counts C) (hg : P.Geometry p j)
    (W : P.Plans (t P.m) (A P.m) (H P.m)) :
    Batch p j P.m C where
  ordinary := P.ordinary hc (A P.m)
  sheets := P.sheets hc W
  nonempty _ hr := P.joint_live hc W hr
  block _ hr := P.joint_block hc W hg hr
  small _ hr := by
    obtain ⟨w,hw,eq⟩ := P.single_member hc hr
    rw [eq]
    exact P.active_size hw
  big _ hr := by
    obtain ⟨v,l,hl,ht,eq⟩ := P.sheet_member hc W hr
    rw [eq]
    apply (P.list_size hl).trans
    rw [ht, t, ← pow_succ]
  separated _ hr := P.joint_sep hc W hg hr
  four B hb := (Nat.cast_le.mpr (P.single_four hc (A P.m) B)).trans (hn.sites B hb)
  cost := P.ordinary_cost hc he.individual
  lists := P.sheets_cost hc W he.threshold (by unfold volume; positivity) hn.anchors

structure Success (c : ℝ) (z : V → Option Bool) : Prop where
  individual : ∀ b, ∀ w ∈ P.R, P.p w * P.product c z b w ≤ A P.m
  total : ∀ b v, (∑ w ∈ P.through v, P.p w * P.product c z b w) ≤ 1 + P.m * H P.m

theorem serve (hc : -1 < c ∧ c < 1)
    (he : MonitorExp.Bounds C P.m) (hn : P.Counts C) (hg : P.Geometry p j) :
    ∃ B : Batch p j P.m C, ∀ z, B.Pass z → P.Success c z := by
  obtain ⟨W⟩ := P.make_plans he hn
  refine ⟨P.batch hc he hn hg W,?_⟩
  intro z h
  exact ⟨P.passed_ordinary hc he.individual h.1,
    P.passed_sheets hc W he.individual he.threshold h.1 h.2⟩

#print axioms serve
end Family
end MonitorLists
/-!
# Collecting the batches for one scale

Estimates hold after taking unions over classes, orientations, lengths
and parameters. Only the total number of such choices is used.
-/

set_option autoImplicit false
open Finset MonitorMerge MonitorExp
open scoped Classical
noncomputable section
namespace MonitorLists
variable {V δ : Type} {p : ℝ → V → δ} {j m : ℕ} {C : ℝ}

theorem classCount_pos (C : ℝ) (m : ℕ) : 0 < classCount C m := by
  unfold classCount
  positivity

theorem volume_pos (C : ℝ) (m : ℕ) : 0 < volume C m := by
  unfold volume
  positivity

theorem sheetCost_nonneg (C : ℝ) (m : ℕ) : 0 ≤ sheetCost C m := by
  have h := volume_pos C m
  unfold sheetCost H
  positivity

/-- Finite set of batches, with possible duplicates identified. -/
structure Collection (p : ℝ → V → δ) (j m : ℕ) (C : ℝ) where
  groups : Finset (Batch p j m C)
  bound : (groups.card : ℝ) ≤ classCount C m

namespace Collection
variable (D : Collection p j m C)

def ordinary : Finset (Test V) := D.groups.biUnion Batch.ordinary
def sheets : Finset (Test V) := D.groups.biUnion Batch.sheets

theorem joint {r : Test V} (hr : r ∈ D.ordinary ∪ D.sheets) :
    ∃ B ∈ D.groups, r ∈ B.ordinary ∪ B.sheets := by
  rcases mem_union.mp hr with h|h
  · obtain ⟨B,hB,hh⟩ := mem_biUnion.mp h
    exact ⟨B,hB,mem_union_left _ hh⟩
  · obtain ⟨B,hB,hh⟩ := mem_biUnion.mp h
    exact ⟨B,hB,mem_union_right _ hh⟩

theorem pass {z : V → Option Bool} (ho : PassAll D.ordinary z) (hs : PassAll D.sheets z)
    {B : Batch p j m C} (hb : B ∈ D.groups) : B.Pass z :=
  ⟨fun r hr => ho r (mem_biUnion.mpr ⟨B,hb,hr⟩),
   fun r hr => hs r (mem_biUnion.mpr ⟨B,hb,hr⟩)⟩

theorem four (Q : Finset V) (hQ : Q.card = 4) :
    ((D.ordinary.filter fun r => Q ⊆ r.sites).card : ℝ) ≤
      classCount C m * fourCount C m := by
  let T := fun B : Batch p j m C => B.ordinary.filter (fun r => Q ⊆ r.sites)
  have h : D.ordinary.filter (fun r => Q ⊆ r.sites) = D.groups.biUnion T := by
    ext r
    simp [ordinary,T,← and_assoc,exists_and_right]
  rw [h]
  have h0 : (D.groups.biUnion T).card ≤ ∑ B ∈ D.groups, (T B).card := card_biUnion_le
  apply (Nat.cast_le.mpr h0).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (s := D.groups) fun B _ => B.four Q hQ).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right D.bound (by unfold fourCount; positivity)

theorem through_cost (R : Batch p j m C → Finset (Test V))
    (v : V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ B, (∑ r ∈ R B with v ∈ r.sites, 1/r.cap) ≤ b) :
    (∑ r ∈ D.groups.biUnion R with v ∈ r.sites, 1/r.cap) ≤ classCount C m * b := by
  let T := fun B => (R B).filter fun r => v ∈ r.sites
  have he : (D.groups.biUnion R).filter (fun r => v ∈ r.sites) = D.groups.biUnion T := by
    ext y
    simp [T,← and_assoc,exists_and_right]
  rw [he]
  apply (cost_union fee fee_nonneg).trans
  apply (sum_le_sum (s := D.groups) fun B _ => h B).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right D.bound hb

theorem cost (he : Bounds C m) (v : V) :
    (∑ r ∈ D.ordinary with v ∈ r.sites, 1/r.cap) ≤ StageRaw.allowance m := by
  have ha : 0 < A m := zero_lt_one.trans_le he.individual
  refine (D.through_cost Batch.ordinary v (by positivity : 0 ≤ 1/A m)
    (fun B => B.cost v)).trans ?_
  rw [mul_one_div]
  exact he.separated

theorem lists (he : Bounds C m) (v : V) :
    (∑ r ∈ D.sheets with v ∈ r.sites, 1/r.cap) ≤ (2:ℝ) ^ (-((m:ℝ) ^ (2.9:ℝ))) := by
  refine (D.through_cost Batch.sheets v (sheetCost_nonneg C m) (fun B => B.lists v)).trans ?_
  apply le_trans _ he.sheets
  unfold sheetCost volume classCount
  exact le_of_eq (by ring)

/-- Assemble possibly different word systems, one per index. -/
theorem collect {ι : Type} (U : Finset ι) (hU : (U.card : ℝ) ≤ classCount C m)
    (ok : ι → (V → Option Bool) → Prop)
    (one : ∀ i ∈ U, ∃ B : Batch p j m C, ∀ z, B.Pass z → ok i z) :
    ∃ D : Collection p j m C, ∀ z, PassAll D.ordinary z → PassAll D.sheets z →
    ∀ i ∈ U, ok i z := by
  have hu : ∀ i : ↥U, ∃ B : Batch p j m C, ∀ z, B.Pass z → ok i.1 z :=
    fun i => one _ i.2
  choose b hb using hu
  let D : Collection p j m C := {
    groups := U.attach.image b
    bound := by
      refine le_trans (Nat.cast_le.mpr card_image_le) ?_
      simpa using hU }
  refine ⟨D,?_⟩
  intro z ho hs i hi
  apply hb ⟨i,hi⟩ z
  exact D.pass ho hs (mem_image_of_mem _ (mem_attach _ _))

#print axioms collect

#print axioms lists
#print axioms cost
end Collection
end MonitorLists
