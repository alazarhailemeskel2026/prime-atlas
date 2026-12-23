import StageLawRoute
import StageRawRates

/-!
# Eligibility from markers and promotions

A position first appears at its marker and next appears exactly when
an earlier active visit deferred to this stage. If all promotions fit
in the schedule, the visiting relation is a terminating path. Equal
current letters have equal eligibility when all their earlier letters
and markers agree.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns
open scoped Classical
noncomputable section

namespace StageLaw

variable {V : Type}

structure Schedule (V : Type) where
  last : ℕ
  first : ℕ → ℕ
  base : History ℕ V
  allowed : ℕ → History ℕ V → Finset (Config V)
  decision : ℕ → History ℕ V → Decision V
  index : ℕ → ℕ → V
  scale : ℕ → History ℕ V → Config V → V → ℕ

namespace Schedule
variable (S : Schedule V)

def eligible (j : ℕ) (u : History ℕ V) (n : ℕ) : Prop :=
  j = S.first n ∨ ∃ i, ∃ _h : i < j,
    eligible i (before S.base i u) n ∧
    S.decision i (before S.base i u) (S.index i n) (u i) = false ∧
    promote i (S.scale i (before S.base i u) (u i) (S.index i n)) = j
termination_by j

def program : Program V where
  stages := range (S.last + 1)
  base := S.base
  allowed := S.allowed
  decision := S.decision
  active := S.eligible
  index := S.index
  charge j u x n := S.scale j u x (S.index j n)
  first := S.first

theorem initial (w : History ℕ V) {n j : ℕ} (h : S.first n = j) :
    S.eligible j (before S.base j w) n := by
  rw [eligible]
  exact Or.inl h.symm

theorem same {m n j : ℕ} (u : History ℕ V) (hf : S.first m = S.first n)
    (he : ∀ i ≤ j, S.index i m = S.index i n) :
    S.eligible j u m ↔ S.eligible j u n := by
  induction j using Nat.strong_induction_on generalizing u with
  | h j ih =>
    conv_lhs => rw [eligible]
    conv_rhs => rw [eligible]
    rw [hf]
    refine or_congr Iff.rfl (exists_congr fun i => exists_congr fun hi => ?_)
    rw [he i hi.le, ih i hi _ (fun k hk => he k (hk.trans hi.le))]

variable {j n : ℕ} {w : History ℕ V}

theorem stage (j : ℕ) : j ∈ S.program.stages ↔ j ≤ S.last := by
  simp only [program,mem_range,Nat.lt_succ_iff]

theorem visit (hj : j ≤ S.last) (n : ℕ) (w : History ℕ V) :
    j ∈ S.program.visits w n ↔ j = S.first n ∨
    ∃ i ∈ S.program.visits w n, i < j ∧ S.program.keepAt w n i = false ∧
      S.program.nextAt w n i = j := by
  rw [Program.visits,mem_filter,and_iff_right ((S.stage j).mpr hj)]
  change S.eligible j (before S.base j w) n ↔ _
  rw [eligible]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,hi,hact,hd,hnext⟩
    rw [before_before S.base w hi.le] at hact hd hnext
    rw [before_lt S.base w hi] at hd hnext
    exact ⟨i,mem_filter.mpr ⟨(S.stage i).mpr (hi.le.trans hj),hact⟩,hi,hd,hnext⟩
  · rintro ⟨i,hi,he,hd,hnext⟩
    refine ⟨i,he,?_⟩
    rw [before_before S.base w he.le,before_lt S.base w he]
    exact ⟨(mem_filter.mp hi).2,hd,hnext⟩

/-- The marker and the next visits must all fit in the schedule. -/
theorem route (hw : S.first n ≤ S.last)
    (hfin : ∀ i ∈ S.program.visits w n, S.program.keepAt w n i = false →
      S.program.nextAt w n i ≤ S.last) :
    S.program.Route w n := by
  refine ⟨(S.visit hw n w).mpr (Or.inl rfl),?_,?_⟩
  · intro j hj
    exact (S.visit ((S.stage j).mp (mem_filter.mp hj).1) n w).mp hj
  · intro j hj hd
    exact (S.visit (hfin j hj hd) n w).mpr
      (Or.inr ⟨j,hj,(Nat.lt_succ_self j).trans_le (le_max_left _ _),hd,rfl⟩)

/-- Bounds on the terminal stage, checked before sampling. -/
structure Ends (N : ℕ) : Prop where
  marker : ∀ n < N, S.first n ≤ S.last
  defer : ∀ i ≤ S.last, ∀ u, S.program.Valid i u → ∀ x ∈ S.allowed i u, ∀ v,
    S.decision i u v x = false →
    i < S.last ∧ ⌊(69/100:ℝ) * Real.logb 2 (S.scale i u x v)⌋₊ ≤ S.last

theorem routes {N : ℕ} {μ : Law (History ℕ V)} {r : S.program.Ready}
    (ho : S.Ends N) (hr : S.program.Runs r μ) (hw : w ∈ μ.support)
    (hn : n < N) : S.program.Route w n := by
  refine S.route (ho.marker n hn) ?_
  intro i hi hd
  have hit := (mem_filter.mp hi).1
  have hu := S.program.toSigning.toScheme.valid hr hw i
  have hx := S.program.toSigning.toScheme.prescribed hr hw i hit
  obtain ⟨hs,hj⟩ := ho.defer i ((S.stage i).mp hit) _ hu _ hx (S.index i n) hd
  exact max_le hs hj

#print axioms same
#print axioms visit
#print axioms routes
end Schedule
end StageLaw

end

/-!
# Choosing the adaptive tables without circularity

A stage table is a function of the incoming raw history. The choice
of this function may depend on all earlier tables, including their
row and support data. The step hypothesis asks only for a table at
each valid message, assuming the preceding choices satisfy the same
test. Finite induction chooses all the tables simultaneously. The
history predicate and eligibility relation are unchanged when the
table beyond the current stage is filled in later.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns
open scoped Classical
noncomputable section

namespace StageLaw

variable {V T : Type}

/-- Single-stage data visible to the sampling process. The type of a
whole table may have extra fields containing row certificates. -/
structure Output (V : Type) where
  allowed : Finset (Config V)
  decision : Decision V
  scale : Config V → V → ℕ

structure Frame (V T : Type) where
  last : ℕ
  first : ℕ → ℕ
  base : History ℕ V
  index : ℕ → ℕ → V
  off : T
  view : ℕ → T → Output V

abbrev Tables (V T : Type) := ℕ → History ℕ V → T

namespace Frame
variable (F : Frame V T) (A : Tables V T)

def fill : Schedule V where
  last := F.last
  first := F.first
  base := F.base
  index := F.index
  allowed j u := (F.view j (A j u)).allowed
  decision j u := (F.view j (A j u)).decision
  scale j u := (F.view j (A j u)).scale

def past (j : ℕ) : Tables V T := before (fun _ _ => F.off) j A

theorem past_eq {i j : ℕ} (hi : i < j) : F.past A j i = A i :=
  before_lt _ _ hi

theorem past_valid (j : ℕ) (u : History ℕ V) :
    (F.fill (F.past A j)).program.Valid j u ↔ (F.fill A).program.Valid j u := by
  unfold Scheme.Valid
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  dsimp only [fill,Schedule.program]
  rw [F.past_eq A hi]

theorem same_eligible {B : Tables V T} {j : ℕ} (he : ∀ i < j, A i = B i)
    (u : History ℕ V) (n : ℕ) :
    (F.fill A).eligible j u n ↔ (F.fill B).eligible j u n := by
  induction j using Nat.strong_induction_on generalizing u with
  | h j ih =>
    conv_lhs => rw [Schedule.eligible]
    conv_rhs => rw [Schedule.eligible]
    refine or_congr Iff.rfl (exists_congr fun i => exists_congr fun hi => ?_)
    refine and_congr (ih i hi (fun k hk => he k (hk.trans hi)) _) ?_
    dsimp only [fill]
    rw [he i hi]

theorem past_eligible (j : ℕ) (u : History ℕ V) (n : ℕ) :
    (F.fill (F.past A j)).eligible j u n ↔ (F.fill A).eligible j u n :=
  F.same_eligible (F.past A j) (fun _ hi => F.past_eq A hi) u n

theorem past_read {i j : ℕ} (hi : i < j) (n : ℕ) (w : History ℕ V) :
    (F.fill (F.past A j)).program.read i n w = (F.fill A).program.read i n w := by
  have he := F.same_eligible (F.past A j) (B := A) (j := i)
    (fun _ hk => F.past_eq A (hk.trans hi)) (before F.base i w) n
  dsimp only [Signing.read,Signing.locked,Schedule.program,fill] at he ⊢
  rw [F.past_eq A hi,he]

/-- The test is evaluated on the earlier tables only. Future entries
are filled with the same fixed dummy value in every such test. -/
def Complete (G : ℕ → History ℕ V → Tables V T → T → Prop) (j : ℕ) : Prop :=
  ∀ i < j, ∀ u, (F.fill A).program.Valid i u → G i u (F.past A i) (A i u)

variable {G : ℕ → History ℕ V → Tables V T → T → Prop}

theorem advance {j : ℕ} (h : F.Complete A G j)
    (hp : ∀ u, (F.fill A).program.Valid j u → ∃ t, G j u (F.past A j) t) :
    ∃ B : Tables V T, F.Complete B G (j+1) := by
  have hex : ∀ u, ∃ t, (F.fill A).program.Valid j u → G j u (F.past A j) t := by
    intro u
    by_cases hu : (F.fill A).program.Valid j u
    · obtain ⟨t,ht⟩ := hp u hu
      exact ⟨t,fun _ => ht⟩
    · exact ⟨F.off,fun h' => (hu h').elim⟩
  choose f hf using hex
  let B := Function.update A j f
  refine ⟨B,?_⟩
  intro i hi u hu
  have hpast : F.past B i = F.past A i := before_update _ _ _ (Nat.lt_succ_iff.mp hi)
  have hv := (F.past_valid B i u).mpr hu
  rw [hpast] at hv ⊢
  have hvalid := (F.past_valid A i u).mp hv
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e | e
  · subst i
    rw [show B j = f from Function.update_self _ _ _]
    exact hf u hvalid
  · rw [show B i = A i from Function.update_of_ne e.ne _ _]
    exact h i e u hvalid

theorem choose_tables
    (step : ∀ j ≤ F.last, ∀ A : Tables V T, F.Complete A G j →
      ∀ u, (F.fill A).program.Valid j u → ∃ t, G j u (F.past A j) t) :
    ∃ A : Tables V T, F.Complete A G (F.last+1) := by
  suffices ∀ n ≤ F.last+1, ∃ A : Tables V T, F.Complete A G n by
    exact this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun _ _ => F.off,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    intro hn
    obtain ⟨A,h⟩ := ih (Nat.le_of_succ_le hn)
    exact F.advance A h (step n (Nat.le_of_succ_le_succ hn) A h)

#print axioms past_eligible
#print axioms past_read
#print axioms choose_tables
end Frame
end StageLaw

end

/-!
# Simultaneous realization of the stage and deferral estimates

The input certificates are single-stage estimates on the allowed
raw configurations at each valid message. They imply all the ordered
product estimates and the array failure bound on the same distribution
of complete traces. Only the raw deferrals count towards the two
per-position bounds. Restricting them to active positions costs nothing.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns StageRaw
open scoped Classical
noncomputable section
namespace StageLaw

variable {V B T : Type} [LinearOrder V]
  {p : ℝ → V → B} {M K J j : ℕ}

structure Standard (p : ℝ → V → B) (M K J j : ℕ) (o : Output V) : Prop where
  laws : ProductLaw o.allowed o.decision (stageBlocks p (2^j)) (tau (2^j) M)
  late : K ≤ j → ∀ v, ((o.allowed.filter fun x => o.decision v x = false).card : ℝ)
    ≤ latePrice 1 j * o.allowed.card
  early : ∀ v s, ((o.allowed.filter fun x =>
    o.decision v x = false ∧ o.scale x v = s).card : ℝ)
      ≤ scalePrice s * o.allowed.card
  next : ∀ x ∈ o.allowed, ∀ v, o.decision v x = false →
    j < J ∧ ⌊(69/100:ℝ) * Real.logb 2 (o.scale x v)⌋₊ ≤ J

namespace Frame
variable (F : Frame V T) (A : Tables V T)

def Standards (p : ℝ → V → B) (M K : ℕ) : Prop :=
  ∀ j ≤ F.last, ∀ u, (F.fill A).program.Valid j u →
    Standard p M K F.last j (F.view j (A j u))

variable {F A}

theorem Standards.laws (h : F.Standards A p M K) :
    (F.fill A).program.Laws (fun j => stageBlocks p (2^j)) (fun j => tau (2^j) M) :=
  ⟨fun j hj u hu => (h j (((F.fill A).stage j).mp hj) u hu).laws⟩

theorem Standards.ends {N : ℕ} (h : F.Standards A p M K)
    (hf : ∀ n < N, F.first n ≤ F.last) : (F.fill A).Ends N :=
  ⟨hf,fun j hj u hu => (h j hj u hu).next⟩

theorem Standards.bounds (h : F.Standards A p M K) :
    (F.fill A).program.Bounds 1 K := by
  constructor
  · intro n j hj hk u hu
    have ho := h j (((F.fill A).stage j).mp hj) u hu
    refine le_trans ?_ (ho.late hk (F.index j n))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hd.2⟩
  · intro n j hj u hu s
    have ho := h j (((F.fill A).stage j).mp hj) u hu
    refine le_trans ?_ (ho.early (F.index j n) s)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hd.1.2,hd.2⟩

/-- One common law contains the full sequence of raw signs. -/
theorem Standards.experiment {N : ℕ} (h : F.Standards A p M K)
    (hf : ∀ n < N, F.first n ≤ F.last) :
    ∃ μ, (F.fill A).program.Runs h.laws.ready μ ∧
      ∀ w ∈ μ.support, ∀ n < N, (F.fill A).program.Route w n := by
  obtain ⟨μ,hr⟩ := h.laws.experiment
  exact ⟨μ,hr,fun _ hw _ hn => (F.fill A).routes (h.ends hf) hr hw hn⟩

#print axioms Standards.laws
#print axioms Standards.bounds
#print axioms Standards.experiment
end Frame
end StageLaw

end
