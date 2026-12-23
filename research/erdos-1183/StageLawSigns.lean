import StageLawKernel
import ForcedWordJoint
import WindowMomentKernels

/-!
# A finite law of complete histories

The set of stages may be any finite subset of a linear order. Inactive
stage entries in a history are fixed to a base trace. At stage j the
input is the same trace with entries at and above j reset to their base
values. Each kernel acts on its input alone. Adding the stages in order
gives all the conditional equations simultaneously on the final law.
-/

set_option autoImplicit false
open Finset WindowMoment
open scoped Classical
noncomputable section

namespace StageLaw

variable {J Y : Type} [LinearOrder J]

def before (base : J → Y) (j : J) (w : J → Y) (i : J) : Y :=
  if i < j then w i else base i

theorem before_lt {i j : J} (base w : J → Y) (h : i < j) :
    before base j w i = w i := if_pos h

theorem before_id {T : Finset J} {j : J} {base w : J → Y}
    (h : ∀ i ∈ T, i < j) (hz : ∀ i ∉ T, w i = base i) :
    before base j w = w := by
  funext i
  by_cases hi : i < j
  · exact if_pos hi
  · exact (if_neg hi).trans (hz i (fun e => hi (h i e))).symm

theorem before_before {i j : J} (base w : J → Y) (h : i ≤ j) :
    before base i (before base j w) = before base i w := by
  funext k
  by_cases hk : k < i
  · simp [before,hk,hk.trans_le h]
  · simp [before,hk]

theorem before_update {i j : J} (base w : J → Y) (z : Y) (h : i ≤ j) :
    before base i (Function.update w j z) = before base i w := by
  funext k
  by_cases hk : k < i
  · simp [before,hk,Function.update_of_ne (hk.trans_le h).ne]
  · simp [before,hk]

theorem before_equiv {i j : J} {base w v : J → Y} (h : i < j)
    (he : before base j w = before base j v) :
    before base i w = before base i v ∧ w i = v i := by
  constructor
  · rw [← before_before base w h.le, he, before_before base v h.le]
  · rw [← before_lt base w h, he, before_lt base v h]

/-- The raw kernel for j may depend on the entire previous record.
The first field fixes a convention for unused keys. -/
structure Process (T : Finset J) (base : J → Y)
    (κ : J → (J → Y) → Law Y) (μ : Law (J → Y)) : Prop where
  idle : ∀ w ∈ μ.support, ∀ i ∉ T, w i = base i
  law : ∀ j ∈ T, μ.Follows (before base j) (fun w => w j) (κ j)

theorem exists_process (T : Finset J) (base : J → Y) (κ : J → (J → Y) → Law Y) :
    ∃ μ, Process T base κ μ := by
  induction T using Finset.induction_on_max with
  | h0 =>
    refine ⟨Law.uniform {base} (singleton_nonempty _), ?_, ?_⟩
    · intro w hw i _
      rw [mem_singleton.mp hw]
    · simp
  | step j T hlt ih =>
    obtain ⟨μ,hμ⟩ := ih
    let K := fun w => κ j (before base j w)
    let L := fun (w : J → Y) z => Function.update w j z
    have step := step_bind μ K L
    refine ⟨bind μ K L, ?_, ?_⟩
    · intro u hu i hi
      obtain ⟨w,hw,z,_,rfl⟩ := step.realize u hu
      obtain ⟨hne,ht⟩ := not_or.mp (mt mem_insert.mpr hi)
      exact (Function.update_of_ne hne z w).trans (hμ.idle w hw i ht)
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact Step.fresh (h := before base i) (π := κ i) step
          (fun w _ z _ => before_update base w z le_rfl)
          (fun _ _ _ _ => Function.update_self _ _ _)
      · exact step.carry (hμ.law i hi)
          (fun w _ z _ => before_update base w z (hlt i hi).le)
          (fun w _ z _ => by simp only [L,Function.update_of_ne (hlt i hi).ne])

variable {T : Finset J} {base : J → Y} {κ : J → (J → Y) → Law Y}
  {μ : Law (J → Y)}

/-- Membership of every current draw in its admissible set, for
every history that can occur in the final process. -/
theorem Process.allowed (hμ : Process T base κ μ) {w : J → Y} (hw : w ∈ μ.support) :
    ∀ j ∈ T, w j ∈ (κ j (before base j w)).support :=
  fun j hj => (hμ.law j hj).mem w hw

#print axioms exists_process
#print axioms Process.allowed
end StageLaw

end

/-!
# Admissibility only along realizable histories

At stage j the prescribed allowed set is needed only when the current
message has base entries at and after j, no assignments on missing stages
and admissible assignments on earlier stages. Off these messages a
one-point kernel completes the specification. Every outcome in the
support of the resulting process uses only prescribed assignments.
-/

set_option autoImplicit false
open Finset WindowMoment
open scoped Classical
noncomputable section

namespace StageLaw

variable {J X : Type} [LinearOrder J]

structure Scheme (J X : Type) where
  stages : Finset J
  base : J → X
  allowed : J → (J → X) → Finset X

namespace Scheme
variable (S : Scheme J X)

/-- Histories at which the local estimate must be proved. -/
def Valid (j : J) (u : J → X) : Prop :=
  before S.base j u = u ∧ (∀ i ∉ S.stages, u i = S.base i) ∧
    ∀ i ∈ S.stages, i < j → u i ∈ S.allowed i (before S.base i u)

/-- Nonemptiness is needed only on actual input messages. -/
def Ready : Prop :=
  ∀ j ∈ S.stages, ∀ u, S.Valid j u → (S.allowed j u).Nonempty

/-- Fallback assignment outside admissible messages. -/
def choices (j : J) (u : J → X) : Finset X :=
  if j ∈ S.stages ∧ S.Valid j u then S.allowed j u else {S.base j}

theorem choices_eq {j : J} {u : J → X} (hj : j ∈ S.stages) (hu : S.Valid j u) :
    S.choices j u = S.allowed j u := if_pos ⟨hj,hu⟩

theorem nonempty (r : S.Ready) (j : J) (u : J → X) : (S.choices j u).Nonempty := by
  unfold choices
  split
  · rename_i h
    exact r j h.1 u h.2
  · exact singleton_nonempty _

def kernel (r : S.Ready) (j : J) (u : J → X) : Law X :=
  Law.uniform (S.choices j u) (S.nonempty r j u)

abbrev Runs (r : S.Ready) (μ : Law (J → X)) :=
  Process S.stages S.base (S.kernel r) μ

theorem realize (r : S.Ready) : ∃ μ, S.Runs r μ :=
  exists_process S.stages S.base (S.kernel r)

theorem valid_of_earlier {w : J → X} {j : J}
    (hi : ∀ i ∉ S.stages, w i = S.base i)
    (ha : ∀ i ∈ S.stages, i < j → w i ∈ S.allowed i (before S.base i w)) :
    S.Valid j (before S.base j w) := by
  refine ⟨before_before _ _ le_rfl, ?_, ?_⟩
  · intro i h
    by_cases e : i < j
    · exact (before_lt S.base w e).trans (hi i h)
    · exact if_neg e
  · intro i h e
    rw [before_before S.base w e.le, before_lt S.base w e]
    exact ha i h e

variable {μ : Law (J → X)} {r : S.Ready}

/-- The first assignment that violated the original specification
would have an admissible incoming message. -/
theorem prescribed (h : S.Runs r μ) {w : J → X} (hw : w ∈ μ.support) :
    ∀ j ∈ S.stages, w j ∈ S.allowed j (before S.base j w) := by
  let bad := S.stages.filter fun j => w j ∉ S.allowed j (before S.base j w)
  by_contra! e
  obtain ⟨k,hk,he⟩ := e
  have hn : bad.Nonempty := ⟨k, mem_filter.mpr ⟨hk,he⟩⟩
  let j := bad.min' hn
  have hj : j ∈ S.stages ∧ w j ∉ S.allowed j (before S.base j w) :=
    mem_filter.mp (min'_mem bad hn)
  have hv : S.Valid j (before S.base j w) := by
    refine S.valid_of_earlier (h.idle w hw) ?_
    intro i hi hij
    by_contra hf
    have hbad : i ∈ bad := mem_filter.mpr ⟨hi,hf⟩
    exact not_le_of_gt hij (min'_le bad i hbad)
  have hg : w j ∈ S.choices j (before S.base j w) := h.allowed hw j hj.1
  rw [S.choices_eq hj.1 hv] at hg
  exact hj.2 hg

theorem valid (h : S.Runs r μ) {w : J → X} (hw : w ∈ μ.support) (j : J) :
    S.Valid j (before S.base j w) :=
  S.valid_of_earlier (h.idle w hw) (fun i hi _ => S.prescribed h hw i hi)

/-- A local event bound in terms of counts at each allowed history
gives a global conditional bound on every incoming message. -/
theorem event (h : S.Runs r μ) {j : J} (hj : j ∈ S.stages)
    (E : (J → X) → X → Prop) {C : ℝ}
    (hc : ∀ u, S.Valid j u →
      (((S.allowed j u).filter (E u)).card : ℝ) ≤ C * (S.allowed j u).card) :
    μ.GivenLE (before S.base j)
      (ind (fun w => E (before S.base j w) (w j))) (fun _ => C) := by
  refine (h.law j hj).given (fun u => ind (E u))
    (fun _ _ => le_rfl) (fun _ _ _ _ _ => rfl) ?_
  intro w hw
  have hv := S.valid h hw j
  have hp : 0 < ((S.allowed j (before S.base j w)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (r j hj _ hv))
  rw [kernel, Law.expect_uniform, S.choices_eq hj hv, div_le_iff₀ hp]
  simpa only [ind, sum_boole] using hc _ hv

theorem probability (h : S.Runs r μ) {j : J} (hj : j ∈ S.stages)
    (E : (J → X) → X → Prop) {C : ℝ}
    (hc : ∀ u, S.Valid j u →
      (((S.allowed j u).filter (E u)).card : ℝ) ≤ C * (S.allowed j u).card) :
    μ.prob (fun w => E (before S.base j w) (w j)) ≤ C := by
  simpa only [Law.const] using (S.event h hj E hc).total_le

#print axioms realize
#print axioms prescribed
#print axioms valid
#print axioms event
#print axioms probability
end Scheme
end StageLaw

end

/-!
# Independent sentinel draws preserve all signing laws

The first coordinate consists of all stages, with arbitrary correlations
between stages. The second coordinate is the independent sentinel draw.
Stage kernels still give the conditional masses when the sentinels are
included in the outcomes. The sentinel kernel given the completed stages
is the same as its unconditional law.
-/

set_option autoImplicit false
open Finset WindowMoment ForcedWord
open scoped Classical
noncomputable section

namespace StageLaw

variable {J Ω Y H X : Type}

theorem joint_step (μ : Law Ω) (ν : Law Y) :
    Step μ (joint μ ν) (fun _ => ν) Prod.mk := by
  refine ⟨?_,joint_expect μ ν⟩
  intro z hz
  obtain ⟨hw,hy⟩ := mem_product.mp hz
  exact ⟨z.1,hw,z.2,hy,rfl⟩

theorem joint_old {μ : Law Ω} {h : Ω → H} {x : Ω → X} {π : H → Law X}
    (hy : μ.Follows h x π) (ν : Law Y) :
    (joint μ ν).Follows (fun w => h w.1) (fun w => x w.1) π :=
  (joint_step μ ν).carry hy (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem joint_sentinel (μ : Law Ω) (ν : Law Y) :
    (joint μ ν).Follows Prod.fst Prod.snd (fun _ => ν) :=
  Step.fresh (h := id) (π := fun _ => ν) (joint_step μ ν)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem joint_event (μ : Law Ω) (ν : Law Y) (A : Ω → Prop) :
    (joint μ ν).prob (fun w => A w.1) = μ.prob A :=
  (joint_step μ ν).prob fun _ _ _ _ => Iff.rfl

theorem joint_observed (μ : Law Ω) (ν : Law Y) (f : Ω → ℝ) :
    (joint μ ν).Observed Prod.fst (fun w => f w.1) :=
  fun _ _ _ _ h => congrArg f h

variable [LinearOrder J] {T : Finset J} {base : J → X} {κ : J → (J → X) → Law X}
  {μ : Law (J → X)}

theorem Process.joint_law (hμ : Process T base κ μ) (ν : Law Y) (j : J) (hj : j ∈ T) :
    (joint μ ν).Follows (fun w => before base j w.1) (fun w => w.1 j) (κ j) :=
  joint_old (hμ.law j hj) ν

/-- An observable depending on one raw draw and its incoming message
is known at the input of each later stage. -/
theorem joint_known (μ : Law (J → X)) (ν : Law Y) (base : J → X) {i j : J}
    (h : i < j) (f : (J → X) → X → ℝ) :
    (joint μ ν).Observed (fun w => before base j w.1)
      (fun w => f (before base i w.1) (w.1 i)) := by
  intro w _ v _ he
  obtain ⟨he',hraw⟩ := before_equiv h he
  dsimp only
  rw [he',hraw]

#print axioms joint_old
#print axioms joint_sentinel
#print axioms joint_event
#print axioms Process.joint_law
#print axioms joint_known
end StageLaw

end

/-!
# Conditional product law on the complete signing experiment

A position reads an active site specified before its current raw draw.
Inactive positions have factor one. The same site can represent several
positions, so the separated estimate includes an injectivity hypothesis.
The raw decision and eligibility rules can change at every history.
This file transports the single-stage estimate to the joint law
including the independent sentinel draw.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns
open scoped Classical
noncomputable section

namespace StageLaw

variable {J V Y I Q : Type} [LinearOrder J]
abbrev History (J V : Type) := J → Config V

/-- Stage decisions and the reading of the signs at positions I. -/
structure Signing (J V I : Type) extends Scheme J (Config V) where
  decision : J → History J V → Decision V
  active : J → History J V → I → Prop
  index : J → I → V

namespace Signing
variable (S : Signing J V I)

/-- The indicator is false when postponed. -/
def locked (j : J) (u : History J V) (x : Config V) (i : I) : Prop :=
  S.active j u i ∧ S.decision j u (S.index j i) x = true

/-- The site output at stage j on a complete raw history. -/
def read (j : J) (i : I) (w : History J V) : Option Bool :=
  if S.locked j (before S.base j w) (w j) i then some (w j (S.index j i)) else none

/-- A product factor with site amplitudes selected before the draw. -/
def localFactor (a : History J V → V → ℝ) (j : J) (i : I)
    (u : History J V) (x : Config V) : ℝ :=
  if S.active j u i then 1 + a u (S.index j i) * Z (S.decision j u) (S.index j i) x else 1

def factor (a : History J V → V → ℝ) (j : J) (i : I) (w : History J V × Y) : ℝ :=
  S.localFactor a j i (before S.base j w.1) (w.1 j)

def message (j : J) (w : History J V × Y) := before S.base j w.1

theorem factor_known (μ : Law (History J V)) (ν : Law Y) {j k : J} (hj : j < k)
    (a : History J V → V → ℝ) (i : I) :
    (ForcedWord.joint μ ν).Observed (S.message k) (S.factor a j i) :=
  joint_known μ ν S.base hj (S.localFactor a j i)

theorem factor_nonneg {a : History J V → V → ℝ}
    (ha : ∀ u v, -1 ≤ a u v ∧ a u v ≤ 1)
    (j : J) (i : I) (w : History J V × Y) : 0 ≤ S.factor a j i w := by
  obtain ⟨hl,hu⟩ := ha (before S.base j w.1) (S.index j i)
  unfold factor localFactor Z raw
  split_ifs <;> linarith

private def rule (j : J) (u : History J V) : Decision V :=
  if S.Valid j u then S.decision j u else fun _ _ => false

variable {r : S.Ready} {μ : Law (History J V)}

/-- The single-stage mean need be bounded only at admissible histories.
For the empty fallback the rule has all gains equal to one. -/
theorem stage
    (h : S.Runs r μ) (ν : Law Y) {j : J} (hj : j ∈ S.stages)
    (q : V → Q) (a : History J V → V → ℝ)
    {n : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (hm : ∀ u, S.Valid j u → ∀ T : Finset V,
      T.card ≤ n → Set.InjOn q T →
      mean (S.allowed j u) (gain (S.decision j u) (a u) T) ≤ D)
    {R : Type} (z : R → I) (U : Finset R) (hU : U.card ≤ n)
    (hi : Set.InjOn (fun l => q (S.index j (z l))) U) :
    (ForcedWord.joint μ ν).GivenLE (S.message j)
      (fun w => ∏ l ∈ U, S.factor a j (z l) w) (fun _ => D) := by
  refine stage_from_mean (h := S.message j)
    (fun w => w.1 j) (S.choices j) (S.nonempty r j) (h.joint_law ν j hj)
    (fun u l => S.active j u (z l)) (fun _ l => S.index j (z l))
    (fun _ => q) (S.rule j) a (fun l => S.factor a j (z l)) U hU
    (fun u => hi.mono (show ↑(U.filter fun l => S.active j u (z l)) ⊆ (↑U : Set R)
      from coe_subset.mpr (filter_subset _ _))) ?_ ?_
  · intro w hw l _
    have hv := S.toScheme.valid h (mem_product.mp hw).1 j
    simp only [factor, localFactor, message, rule, if_pos hv]
  · intro u T hT hq
    by_cases hu : S.Valid j u
    · rw [S.toScheme.choices_eq hj hu, rule, if_pos hu]
      exact hm u hu T hT hq
    · simpa [Scheme.choices,hu,rule,gain,Z,mean] using hD

#print axioms factor_known
#print axioms factor_nonneg
#print axioms stage
end Signing
end StageLaw

end
