import StageRawLate
import StageChainRows

/-!
# Raw law from the common stage row data

Use the individual rows of scale at most n², selected from the whole
priority list by StageChain.locals. All of the list rows and larger
individual rows remain in the stage rule, so the cap conclusion covers
them as well. The same row data and introduction plans can be used
when estimating deferrals.

The first application permits arbitrary localized symmetric tests with
the prescribed scale-wise failure sum. The second applies to the late
two-sided test with the preceding marker and count estimates.
-/

set_option autoImplicit false
open Finset PredictableSigns StageBudgets StageChain
open scoped Classical
noncomputable section

namespace StageRaw

variable {V I J β : Type} [Fintype V] [LinearOrder V] [DecidableEq I]
  {P : Stage V I ℝ} {t : Plan V} {D : I → Plan V}
  {i d M : ℕ} {C K H B : ℝ} {p : ℝ → V → β}
  {m : I → ℕ} {sheet sep : I → Prop}
  {bad : J → Finset (Config V)} {F : Finset J} {U : J → Finset V} {r : J → ℕ}

theorem scale_input_of_rows
    (h : RowData P p i M m sheet sep C) (hlen : Lengths P D m B d)
    (hrange : ∀ j ∈ F, max (2 ^ i) M ≤ r j ∧ r j ≤ (2 ^ i) ^ 2)
    (hsize : ∀ j ∈ F, (U j).card ≤ r j)
    (hmass : ∀ v s, max (2 ^ i) M ≤ s → s ≤ (2 ^ i) ^ 2 →
      (∑ j ∈ testsAt F U r v s, probability (bad j)) ≤ allowance s) :
    ScaleInput (2 ^ i) M B d P D (locals P m sheet (2 ^ i)) bad F U m r := by
  refine ⟨?_, hrange, ?_, hsize, ?_, ?_, hmass⟩
  · intro a ha
    obtain ⟨hp, _, hb⟩ := locals_mem.mp ha
    exact ⟨h.lower a hp, hb⟩
  · intro a ha
    obtain ⟨hp, hs, _⟩ := locals_mem.mp ha
    exact h.small a hp hs
  · exact fun a ha => hlen a (locals_mem.mp ha).1
  · exact fun v s hs _ => h.local_mass v s hs

variable [LinearOrder β]

/-- The direct raw tests may be chosen arbitrarily subject to the
geometric, symmetry and single-scale failure hypotheses. -/
theorem table_of_rows
    (h : RowData P p i M m sheet sep C) (hlen : Lengths P D m B d)
    (hM : Threshold B d M) (hn : Nested p)
    (ht : Intro P t D) (hp : PlanBlocks t (stageBlocks p (2 ^ i)))
    (hq : Monotone (stageBlocks p (2 ^ i)))
    (hl : ScaleBlocks p P.priority.toFinset (supp P) m)
    (hr : ScaleBlocks p F U r)
    (hrange : ∀ j ∈ F, max (2 ^ i) M ≤ r j ∧ r j ≤ (2 ^ i) ^ 2)
    (hsize : ∀ j ∈ F, (U j).card ≤ r j)
    (hmass : ∀ v s, max (2 ^ i) M ≤ s → s ≤ (2 ^ i) ^ 2 →
      (∑ j ∈ testsAt F U r v s, probability (bad j)) ≤ allowance s)
    (hs : Localized bad F U) (hsym : SymmetricFamily bad F U)
    (hempty : ∀ j ∈ F, ¬(U j).Nonempty → bad j = ∅) :
    TableLaw P t D (locals P m sheet (2 ^ i)) bad F
      (stageBlocks p (2 ^ i)) (tau (2 ^ i) M) := by
  have x := scale_input_of_rows h hlen hrange hsize hmass
  have hb : ScaleBlocks p (locals P m sheet (2 ^ i)) (supp P) m :=
    fun a ha => hl a (mem_filter.mp ha).1
  exact x.table_law hM ht.sorted hp hq
    (fun a ha => ht.inside a (locals_mem.mp ha).1)
    (hb.within hn (fun a ha => (x.row_range a ha).2))
    (hr.within hn (fun j hj => (hrange j hj).2)) hs hsym hempty

/-- Common inputs for the late test and the deferral bounds. -/
theorem late_table_of_rows
    (h : RowData P p i M m sheet sep C) (hlen : Lengths P D m B d)
    (hM : Threshold B d M) (hn : Nested p)
    (ht : Intro P t D) (hp : PlanBlocks t (stageBlocks p (2 ^ i)))
    (hq : Monotone (stageBlocks p (2 ^ i)))
    (hl : ScaleBlocks p P.priority.toFinset (supp P) m)
    (hr : ScaleBlocks p F U r)
    (hx : LateTests i M K H F U r) (hc : LateThreshold K H M) :
    TableLaw P t D (locals P m sheet (2 ^ i)) (fun j => lateFailure (U j)) F
      (stageBlocks p (2 ^ i)) (tau (2 ^ i) M) :=
  table_of_rows h hlen hM hn ht hp hq hl hr (fun _ hj => (hx.range hc hj).2)
    hx.size (hx.mass hc) (late_localized F U) (late_symmetric F U) (fun _ _ => late_empty)

#print axioms scale_input_of_rows
#print axioms table_of_rows
#print axioms late_table_of_rows

end StageRaw

