import LabelTreeBridge
import StageRawBridge
import StageChainTheorem

/-!
# One signing stage with all local geometry discharged

The shape constants C, K, H bound the row sizes and four-site count,
the number of triggered tests through a site, and the omissions. One
cutoff serves every stage, with a second threshold on the stage index
only for the all-scale deferral bound. The allowed configurations are
given explicitly by the original joint conditioning law. The same set
serves the signs, row caps, balance tests and both deferral estimates.
-/

set_option autoImplicit false
open Finset StageBudgets PredictableSigns StageRaw StageChain Filter
open scoped Classical
noncomputable section

namespace LabelTree

/-- No parameter here depends on a realized sign, history, or site count. -/
structure Cutoff (C K H : ℝ) (M j₀ : ℕ) : Prop where
  raw : StageRaw.Threshold (8 * max 1 C) 5 M
  late : LateThreshold K H M
  chain : StageChain.Threshold C (8 * max 1 C) 5 M j₀

theorem cutoff {C : ℝ} (hC : 0 ≤ C) (K H : ℝ) :
    ∃ j₀ M₀ : ℕ, ∀ M ≥ M₀, Cutoff C K H M j₀ := by
  have h : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hb : (1 : ℝ) ≤ 8 * max 1 C := by linarith only [h]
  have hc : C ≤ 8 * max 1 C := by linarith only [h,le_max_right (1 : ℝ) C]
  obtain ⟨a,ha⟩ := combined_cutoff (zero_le_one.trans hb) 5 K H
  obtain ⟨j₀,hj⟩ := StageChain.threshold hC hb hc 5
  obtain ⟨b,hb'⟩ := eventually_atTop.mp hj
  refine ⟨j₀,max a b,fun M hM => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hM
  exact ⟨(ha M h₁).1,(ha M h₁).2,hb' M h₂⟩

namespace Realization

variable {V I J α : Type} [Fintype V] [LinearOrder V] [DecidableEq I]
  {P : ℕ → V → α} (R : Realization P)

def allowed (S : Stage V I ℝ) (m : I → ℕ) (sheet : I → Prop) (j : ℕ)
    (F : Finset J) (U : J → Finset V) : Finset (Config V) :=
  accepted S (R.D S m) (locals S m sheet (2^j)) (fun a => lateFailure (U a)) F

/-- A simultaneous stage conclusion on a single explicitly conditioned set. -/
structure Single (S : Stage V I ℝ) (m : I → ℕ) (sheet : I → Prop) (j M j₀ : ℕ)
    (F : Finset J) (U : J → Finset V) : Prop where
  law : TableLaw S R.t (R.D S m) (locals S m sheet (2^j))
    (fun a => lateFailure (U a)) F (stageBlocks R.p (2^j)) (tau (2^j) M)
  bounds : Bounds S R.t m (R.allowed S m sheet j F U) j j₀
  witness : ∀ x v, S.keep R.t v x = false →
    max (2^j) M ≤ cause S R.t m x v ∧
      ∃ i ∈ S.priority, v ∈ supp S i ∧ m i = cause S R.t m x v

variable {S : Stage V I ℝ} {m : I → ℕ} {sheet sep : I → Prop} {j M j₀ : ℕ}
  {C K H : ℝ} {F : Finset J} {U : J → Finset V} {r : J → ℕ}

theorem single (hcut : Cutoff C K H M j₀)
    (h : RowData S R.p j M m sheet sep C)
    (hb : ScaleBlocks R.p S.priority.toFinset (supp S) m)
    (hl : LateTests j M K H F U r)
    (ht : ScaleBlocks R.p F U r) :
    R.Single S m sheet j M j₀ F U := by
  have hi := R.intro_scale hb
  have hn := R.lengths h
  have hw := late_table_of_rows h hn hcut.raw R.nested hi (R.stage_blocks _)
    (R.stage_mono _) hb ht hl hcut.late
  exact ⟨hw,h.bounds R.nested hcut.chain hn hi hw,
    fun _ v hd => h.cause_valid (R.complete v) hd⟩

end Realization

#print axioms cutoff
#print axioms Realization.single

end LabelTree
