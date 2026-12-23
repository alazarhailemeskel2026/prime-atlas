import MonitorExpClasses
import MonitorExpRaw

/-!
# A shared index for the main, ordinary balance and triggered requests

At scale m each allowed combination of length, tier, parameter and
orientation carries a single stage-by-stage charge. A late request
cites this same charge at an earlier stage. The common catalogue
has a spare coordinate for that stage. The flags use true for the main
parameter. Disabled classes can be dropped before any count.
-/

set_option autoImplicit false
open Finset MonitorLists StageRaw
open LocalDeletion.Marker.Data (Tier)
open scoped Classical
noncomputable section
namespace MonitorExp.Classes

variable {L W X V δ H : Type} {N : ℕ}
  {k : LabelPrefix.Keys L V N} {F : LabelPrefix.Family k W X}
  [LinearOrder V] [Fintype X]
  {p : ℝ → V → δ} {C E : ℝ} {m M₀ : ℕ}

structure Choices (F : LabelPrefix.Family k W X) (H : Type) where
  classes : ℕ → Finset H
  group : ℕ → ℕ → Tier H → LabelPrefix.Group F
  base : ℕ → Tier H → ℝ
  amplitude : ℕ → Bool → ℝ
  stop : ℕ → Bool → ℕ
  active : ℕ → ℕ → Tier H → Bool → Prop

namespace Choices
variable (A : Choices F H) (p : ℝ → V → δ) (C E : ℝ)

def charge (m l : ℕ) (t : Tier H) (a b : Bool) :=
  Demand.records (A.group m l t) (A.base m t) (A.amplitude m a) b m (A.stop m a)

def need (m l j : ℕ) (t : Tier H) (b : Bool) :=
  Late.Need.records (A.group m l t) p C E (A.base m t) (A.amplitude m true) b
    m j (A.stop m true)

def enabled : Tier H → Prop
  | .supplied _ => True
  | _ => False

def ordinary (m : ℕ) :=
  ((tags (A.classes m) m).filter (fun i => A.active m i.1 i.2.2.1 i.2.2.2.1)).image
    (fun i => A.charge m i.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)

def jobs (m : ℕ) :=
  ((tags (A.classes m) m).filter (fun i => A.active m i.1 i.2.2.1 true ∧
    enabled i.2.2.1 ∧ i.2.1 ≤ triggerEnd m)).image
    (fun i => A.need p C E m i.1 i.2.1 i.2.2.1 i.2.2.2.2)

omit [LinearOrder V] in
theorem mem_ordinary {l : ℕ} {t : Tier H} {a : Bool}
    (hl : l ≤ m) (ht : t ∈ tiers (A.classes m)) (ha : A.active m l t a) (b : Bool) :
    A.charge m l t a b ∈ A.ordinary m :=
  mem_image.mpr ⟨(l,0,t,a,b),mem_filter.mpr
    ⟨mem_tags.mpr ⟨hl,Nat.zero_le _,ht⟩,ha⟩,rfl⟩

theorem mem_jobs {l j : ℕ} {d : H}
    (hm : 2 ^ 250 ≤ m) (hl : l ≤ m) (hd : d ∈ A.classes m)
    (ha : A.active m l (.supplied d) true) (hj : j ≤ triggerEnd m) (b : Bool) :
    A.need p C E m l j (.supplied d) b ∈ A.jobs p C E m := by
  have hjm := ((hj.trans_lt (late_stage_bounds hm).1).trans
    (Nat.lt_two_pow_self : lateStage m < 2 ^ lateStage m)).le.trans (late_stage_bounds hm).2.1
  exact mem_image.mpr ⟨(l,j,.supplied d,true,b),mem_filter.mpr
    ⟨mem_tags.mpr ⟨hl,hjm,supplied hd⟩,ha,trivial,hj⟩,rfl⟩

theorem prior {a : Late.Need V} (ha : a ∈ A.jobs p C E m) :
    a.prior ∈ A.ordinary m := by
  obtain ⟨⟨l,j,t,q,b⟩,h,rfl⟩ := mem_image.mp ha
  obtain ⟨ht,hen,_,_⟩ := mem_filter.mp h
  obtain ⟨hl,_,ht'⟩ := mem_tags.mp ht
  exact A.mem_ordinary hl ht' hen b

variable {p C E A}

structure Valid (A : Choices F H) (p : ℝ → V → δ) (C E : ℝ) (m : ℕ) : Prop where
  count : ((tags (A.classes m) m).card:ℝ) ≤ classCount C m
  charges : ∀ l ≤ m, ∀ t ∈ tiers (A.classes m), ∀ a, A.active m l t a →
    ∀ b, (A.charge m l t a b).Feasible p m C ∧ 2 ^ A.stop m a ≤ m
  late : ∀ l ≤ m, ∀ t ∈ tiers (A.classes m), A.active m l t true → enabled t →
    ∀ j ≤ triggerEnd m, ∀ b, (A.need p C E m l j t b).Feasible p C E m

namespace Valid
variable (h : A.Valid p C E m)

def requests (h : A.Valid p C E m) : Requests p m C where
  U := A.ordinary m
  count := (Nat.cast_le.mpr (card_image_le.trans (card_filter_le _ _))).trans h.count
  feasible := by
    intro d hd
    obtain ⟨⟨l,j,t,a,b⟩,h',rfl⟩ := mem_image.mp hd
    obtain ⟨ht,hen⟩ := mem_filter.mp h'
    obtain ⟨hl,_,ht'⟩ := mem_tags.mp ht
    exact (h.charges l hl t ht' a hen b).1
  stop := by
    intro d hd
    obtain ⟨⟨l,j,t,a,b⟩,h',rfl⟩ := mem_image.mp hd
    obtain ⟨ht,hen⟩ := mem_filter.mp h'
    obtain ⟨hl,_,ht'⟩ := mem_tags.mp ht
    exact (h.charges l hl t ht' a hen b).2

theorem holds_late (hC : 0 ≤ C) (ht : LateThreshold (Late.K C) E M₀) (hm : M₀ ≤ m)
    (u : StageLaw.Trace V) (e : V → Prop)
    (hu : ∀ j < lateStage m, h.requests.holds j u) :
    ∃ S : Late.Slice p C E m, Late.raw (A.jobs p C E) m u e S.tests := by
  refine Late.supply (A.jobs p C E) h.requests hC ht hm ?_ ?_ u e hu
  · exact (Nat.cast_le.mpr (card_image_le.trans (card_filter_le _ _))).trans h.count
  intro a ha
  refine ⟨A.prior p C E ha,?_⟩
  obtain ⟨⟨l,j,t,q,b⟩,h',rfl⟩ := mem_image.mp ha
  obtain ⟨ht,hen,hr,hj⟩ := mem_filter.mp h'
  obtain ⟨hl,_,ht'⟩ := mem_tags.mp ht
  exact h.late l hl t ht' hen hr j hj b

#print axioms requests
#print axioms holds_late
end Valid
end Choices
end MonitorExp.Classes