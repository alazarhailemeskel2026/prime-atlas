import StageChainEstimate
import StageChainFees
import StageChainLink

/-!
# The two deferral estimates for the conditioned stage law

At fixed shape and scale constants, the lower cutoff M is chosen once
for every stage. A separate lower bound on the stage index is used only
for the all-scale deferral probability. The setup is deterministic through
RowData and Intro. The only distributional input is the signing law
TableLaw, including its pointwise exclusions for local individual rows.

The charge bound also holds at scale zero, where its right-hand side
is the trivial probability one. Every positive charge is witnessed by
the responsible row of that scale at the very same visit.
-/

set_option autoImplicit false
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns Powers StageRaw

variable {V I J β : Type} [LinearOrder V] [Fintype V] [DecidableEq I]
  {P : Stage V I ℝ} {t : Plan V} {D : I → Plan V} {L : Finset I}
  {p : ℝ → V → β} {q : V → β} {C K τ : ℝ} {v : V} {m : I → ℕ} {j d M s : ℕ}
  {sheet sep : I → Prop} {bad : J → Finset (Config V)} {F : Finset J}

theorem RowData.prices (H : RowData P p j M m sheet sep C)
    (R : Rates j M) (N : Nested p) (hK : Calibrated K d M) (hCK : C ≤ K)
    (B : Lengths P D m K d) :
    Prices P D (locals P m sheet (2^j)) (stageBlocks p (2^j)) (tau (2^j) M) (2^j) m C := by
  refine ⟨fun _ hi => (locals_mem.mp hi).1, ?_, ?_, H.all_four, H.all_prices R N hK hCK B,
    H.extra_prices R N hK hCK B⟩
  · intro i hi
    exact (le_max_left _ _).trans (H.lower i hi)
  · intro i hi
    obtain ⟨hip,hn,hle⟩ := locals_mem.mp hi
    exact ⟨hle,H.small i hip hn⟩

omit [DecidableEq I] in
theorem moments_of_table (T : TableLaw P t D L bad F q τ) (ht : 0 ≤ τ) :
    Moments (accepted P D L bad F) (P.keep t) q τ :=
  ⟨T.positive,ht,T.unrestricted,T.isolated⟩

omit [DecidableEq I] in
theorem safe_of_table (T : TableLaw P t D L bad F q τ) :
    ∀ x ∈ accepted P D L bad F, Safe P D L x := T.rawSafe

/-- A single cutoff on the scale and a single cutoff on the stage index
suffice over every finite site set, list of rows and conditioning history. -/
structure Threshold (C K : ℝ) (d M j₀ : ℕ) : Prop where
  le : C ≤ K
  rates : ∀ j, Rates j M
  calibrated : Calibrated K d M
  stages : ∀ j ≥ j₀, Large C (2 ^ j)

theorem threshold {C K : ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K) (hCK : C ≤ K) (d : ℕ) :
    ∃ j₀, ∀ᶠ M : ℕ in atTop, StageChain.Threshold C K d M j₀ := by
  obtain ⟨M₀,hM⟩ := rates_eventually
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (large_eventually hC)
  refine ⟨j₀,?_⟩
  filter_upwards [eventually_ge_atTop M₀,calibrated_eventually hK d] with M hM₀ h
  exact ⟨hCK,hM M hM₀,h,fun j hj => hj₀ _ (hj.trans Nat.lt_two_pow_self.le)⟩

structure Bounds (P : Stage V I ℝ) (t : Plan V) (m : I → ℕ) (A : Finset (Config V))
    (j j₀ : ℕ) : Prop where
  scales : ∀ v ∈ t.sites, ∀ s,
    ((A.filter fun x => P.keep t v x = false ∧ cause P t m x v = s).card : ℝ)
      ≤ Powers.single s * A.card
  stages : j₀ ≤ j → ∀ v ∈ t.sites,
    ((A.filter fun x => P.keep t v x = false).card : ℝ) ≤ late (2 ^ j) * A.card

theorem RowData.bounds {j₀ : ℕ} (H : RowData P p j M m sheet sep C)
    (N : Nested p) (Q : StageChain.Threshold C K d M j₀) (B : Lengths P D m K d)
    (G : Intro P t D)
    (T : TableLaw P t D (locals P m sheet (2^j))
      bad F (stageBlocks p (2^j)) (tau (2^j) M)) :
    Bounds P t m (accepted P D (locals P m sheet (2^j)) bad F) j j₀ := by
  have h := H.prices (Q.rates j) N Q.calibrated Q.le B
  have hm := moments_of_table T (tau_pos _ _).le
  exact ⟨fun _ hv => h.cause_bound G hm hv,
    fun hj _ hv => h.defer_bound G hm (safe_of_table T) hv (Q.stages j hj)
      (Q.rates j).survival⟩

theorem RowData.cause_valid (H : RowData P p j M m sheet sep C) {x : Config V}
    (hv : v ∈ t.sites) (hd : P.keep t v x = false) :
    max (2^j) M ≤ cause P t m x v ∧
      ∃ i ∈ P.priority, v ∈ supp P i ∧ m i = cause P t m x v := by
  obtain ⟨i,hi,he⟩ := cause_spec m hv hd
  obtain ⟨hip,his⟩ := hi.row
  exact ⟨(H.lower i hip).trans_eq he,i,hip,his,he⟩

#print axioms threshold
#print axioms RowData.prices
#print axioms RowData.bounds
#print axioms RowData.cause_valid

end StageChain