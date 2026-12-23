import StageLawArray
import StageLawPrice
import LabelTreeLaw
import WindowMomentExponents
import ForcedWordWindow
import StageLawPlan
import StageLawRectangle

/-!
# A common lower cutoff for all signing estimates

The raw and deferral thresholds are uniform in the history, number
of sites and terminal stage. The lower length slope and the pilot
scale multiplier are fixed before the cutoff. The remaining fields
of the forced-word configuration may be selected afterwards. The
sentinel overhead depends only on the lower slope and the bias.
-/

set_option autoImplicit false
open Finset Filter WindowMoment
open scoped Classical
noncomputable section
namespace StageLaw

variable {p C K H l D : ℝ} {B M j₀ : ℕ}

structure Tuned (c : ForcedWord.Config) (p C K H D : ℝ) (j₀ : ℕ) : Prop where
  block : LabelTree.Cutoff C K H c.start j₀
  cost : Cheap c.start
  large : 2^250 ≤ c.start
  early : ∀ m ≥ c.start, 4780 * (m:ℝ)^(0.990:ℝ) ≤ (m:ℝ)^(0.992:ℝ) / 2
  balance : ∀ m ≥ c.start, Balance.Margin c.lower D m
  array : ∀ m ≥ c.start, Cut 1 (2*c.B+1) j₀ m
  sentinel : ∀ m ≥ c.start, ∀ k ≤ m, ForcedWord.overhead c p m (m^2*k) ≤ 2

theorem uniform_overhead (l : ℝ) (hp : 0 < p) :
    ∃ M : ℕ, ∀ c : ForcedWord.Config, c.lower = l →
      ∀ m ≥ M, ∀ k ≤ m, ForcedWord.overhead c p m (m^2*k) ≤ 2 := by
  by_cases h : ∃ c : ForcedWord.Config, c.lower = l
  · obtain ⟨c,hc⟩ := h
    obtain ⟨M,hM⟩ := ForcedWord.overhead_bounded c hp
    refine ⟨M,?_⟩
    intro c' hc' m hm k hk
    simpa only [ForcedWord.overhead, ForcedWord.slope, hc,hc'] using hM m hm k hk
  · exact ⟨0,fun c hc => (h ⟨c,hc⟩).elim⟩

theorem tune (hp : 0 < p) (hC : 0 ≤ C) (K H : ℝ) (hl : 0 < l) (hD : 0 ≤ D) (B : ℕ) :
    ∃ j₀ M : ℕ, ∀ c : ForcedWord.Config, c.lower = l → c.B = B → M ≤ c.start →
      Tuned c p C K H D j₀ := by
  obtain ⟨j₀,u₁,h₁⟩ := LabelTree.cutoff hC K H
  obtain ⟨u₂,h₂⟩ := cheap
  obtain ⟨u₃,h₃⟩ := eventually_atTop.mp WindowMoment.Schedule.early_room
  obtain ⟨u₄,h₄⟩ := Balance.margin hl hD
  obtain ⟨u₅,h₅⟩ := cutoff (by norm_num : (0:ℝ)<1) (2*B+1) j₀
  obtain ⟨u₆,h₆⟩ := uniform_overhead l hp
  refine ⟨j₀,u₁+u₂+u₃+u₄+u₅+u₆+2^250,?_⟩
  intro c hc hB hm
  refine ⟨h₁ _ (by omega),h₂ _ (by omega),by omega,
    fun m h => h₃ m (by omega),?_,?_,fun m h => h₆ c hc m (by omega)⟩
  · intro m h
    rw [hc]
    exact h₄ _ (by omega)
  · intro m h
    rw [hB]
    exact h₅ _ (by omega)

#print axioms uniform_overhead
#print axioms tune
end StageLaw

end

/-!
# One realized distribution for all arrays

The recipe gives all history-dependent tables, and the marker bound
places every initial visit in the finite experiment. The remaining
deterministic certificate concerns the record products on each
admissible trace. It has no average or probability hypothesis.

The existence statement selects one law satisfying every prescribed
array bound simultaneously. The events are allowed to differ with the
array. The conditional laws needed for the shorter windows hold on
that very same space of outcomes.
-/

set_option autoImplicit false
open Finset WindowMoment
open scoped Classical
noncomputable section

namespace StageLaw.Schedule
variable {V : Type} (S : StageLaw.Schedule V)

theorem covers {m : ℕ} (hu : m < 2^S.last) (i : ℕ) (hi : 2^i ≤ m) :
    i ∈ S.program.stages := by
  apply (S.stage i).mpr
  by_contra! hn
  exact not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<2) hn.le).trans hi) hu

theorem balance_range {m : ℕ} (hm : 1 ≤ m) (hu : m < 2^S.last)
    (i : ℕ) (hi : i ≤ LocalDeletion.Marker.Data.balance m) :
    i ∈ S.program.stages := by
  apply S.covers hu i
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hz := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hp
  have hb : (LocalDeletion.Marker.Data.balance m:ℝ) ≤ Real.logb 2 m :=
    (Nat.floor_le (mul_nonneg (by norm_num) hz)).trans (by linarith)
  have h := (Nat.cast_le.mpr hi).trans hb
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith),Real.rpow_natCast] at h
  exact_mod_cast h

#print axioms balance_range
end StageLaw.Schedule

namespace StageLaw.Outline
variable {V L α U : Type} [LinearOrder V] [Fintype V] {P : ℕ → V → α}
  {R : LabelTree.Realization P} {C K H D p : ℝ} {j₀ N M : ℕ}
  {c : ForcedWord.Config} {slow : ℕ → U} {regular : ℕ → ℕ → ℕ → ℕ → Prop}
  {G : Recipe R L C c.start} {F : Outline V} {A : Charts R L C M}

/-- The histogram or score assumptions are checked pointwise on
admissible traces. No law has to be chosen to state them. -/
def Certified (F : Outline V) (c : ForcedWord.Config) (K H : ℝ) (G : Recipe R L C c.start)
    (N : ℕ) (slow : ℕ → U) (regular : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ A, F.Built K H G A → ∀ w, F.Admitted A w →
    (∀ n < N, (F.program A).Route w n) →
    (F.program A).Catalog c N slow regular w

theorem Build.sample (h : F.Build K H G) (hc : Tuned c p C K H D j₀)
    (hf : ∀ n < N, F.first n ≤ F.last) (hR : F.Certified c K H G N slow regular) :
    ∃ A, ∃ hA : F.Built K H G A, ∃ μ,
      (F.program A).Runs (hA.standards hc.block).laws.ready μ ∧
      (∀ w ∈ μ.support, ∀ n < N, (F.program A).Route w n) ∧
      (∀ w ∈ μ.support, (F.program A).Catalog c N slow regular w) ∧
      ForcedWord.ArrayTail c N slow μ (F.program A).signs 1 := by
  obtain ⟨A,ha⟩ := h.assemble
  have hb : F.Built K H G A := ha
  obtain ⟨μ,hr,hp⟩ := hb.experiment hc.block hf
  have ht (w) (hw : w ∈ μ.support) :=
    hR A hb w (admitted (F := F) (A := A) hr hw) (hp w hw)
  refine ⟨A,hb,μ,hr,hp,ht,?_⟩
  exact (F.program A).arrayTail hr (hb.standards hc.block).bounds hc.array hp
    (fun w hw => (F.program A).records_of_catalog (ht w hw))

#print axioms Build.sample
end StageLaw.Outline

end
