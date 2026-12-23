import StageRawDefs

/-!
# A single table law with additional symmetric raw tests

The local row tables are the left summands and the direct raw tests are
the right summands. The asymmetric local lemma uses exactly twice the
unconditional failure probability of each summand. We only require an
upper bound on their incident sums, using the deterministic table count
on the left and the exact probability on the right.

The plan and all inputs may be fixed after observing earlier stages.
The asserted mean bounds use the single uniform law on accepted inputs.
-/

set_option autoImplicit false
open Finset PredictableSigns StageBudgets
open scoped Classical
noncomputable section

namespace StageRaw

variable {V I J β : Type} [Fintype V] [LinearOrder V]
  {P : Stage V I ℝ} {t : Plan V} {D : I → Plan V} {L : Finset I}
  {bad : J → Finset (Config V)} {F : Finset J} {U : J → Finset V}
  {q : V → β} {τ : ℝ} {B : ℕ}

theorem mem_accepted {x : Config V} : x ∈ accepted P D L bad F ↔
    (∀ i ∈ L, (P.row i).rawSafe (D i) x) ∧ (∀ j ∈ F, x ∉ bad j) := by
  rw [accepted, mem_avoid]
  constructor
  · intro h
    constructor
    · intro i hi
      by_contra hx
      exact h (.inl i) (inl_mem_disjSum.mpr hi) (mem_filter.mpr ⟨mem_univ _, hx⟩)
    · exact fun j hj => h (.inr j) (inr_mem_disjSum.mpr hj)
  · rintro ⟨hl, hr⟩ (i | j) h
    · exact fun hx => (mem_filter.mp hx).2 (hl i (inl_mem_disjSum.mp h))
    · exact hr j (inr_mem_disjSum.mp h)

omit [Fintype V] [LinearOrder V] in
/-- A subplan of a traversal through distinct sites also visits distinct sites. -/
theorem inside_nodup {u : Plan V} (h : u.Inside t) (hn : t.sites.Nodup) :
    u.sites.Nodup := by
  induction h with
  | here => exact hn
  | earlier _ ih => exact ih (List.Nodup.of_append_left hn)
  | child _ ih => exact ih (List.Nodup.of_append_right hn)

theorem combined_localized (hn : ∀ i ∈ L, (D i).sites.Nodup)
    (hs : Localized bad F U) : Localized (failures P D bad) (L.disjSum F) (supports P U) := by
  rintro (i | j) h
  · exact rowFailures_localized P.row D hn i (inl_mem_disjSum.mp h)
  · exact hs j (inr_mem_disjSum.mp h)

theorem combined_symmetric (hs : SymmetricFamily bad F U) :
    SymmetricFamily (failures P D bad) (L.disjSum F) (supports P U) := by
  rintro (i | j) h
  · obtain ⟨i', hi', he, hf⟩ := rowFailures_symmetric P.row D L i (inl_mem_disjSum.mp h)
    exact ⟨.inl i', inl_mem_disjSum.mpr hi', he, hf⟩
  · obtain ⟨j', hj', he, hf⟩ := hs j (inr_mem_disjSum.mp h)
    exact ⟨.inr j', inr_mem_disjSum.mpr hj', he, hf⟩

omit [LinearOrder V] in
theorem combined_blocks (hl : WithinBlocks q L (fun i => rowSupport (P.row i)))
    (hr : WithinBlocks q F U) : WithinBlocks q (L.disjSum F) (supports P U) := by
  rintro (i | j) h
  · exact hl i (inl_mem_disjSum.mp h)
  · exact hr j (inr_mem_disjSum.mp h)

theorem fairCharge_eq (bad : J → Finset (Config V)) (j : J) :
    fairCharge bad j = 2 * probability (bad j) := by
  rw [fairCharge, probability, mul_div_assoc]

theorem fairCharge_nonneg (bad : J → Finset (Config V)) (j : J) :
    0 ≤ fairCharge bad j := by
  unfold fairCharge
  positivity

theorem local_charge_le {i : I} (hi : (D i).sites.Nodup) :
    fairCharge (failures P D bad) (.inl i) ≤ rowCharge (P.row i) (D i) := by
  have hp : (0 : ℝ) < Fintype.card (Config V) := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_le_iff₀ hp).mpr (rowFailure_card _ hi)

/-- Each occurrence of each event is paid at its own index. -/
theorem combined_incidence (P : Stage V I ℝ) (bad : J → Finset (Config V))
    (F : Finset J) (U : J → Finset V)
    (hn : ∀ i ∈ L, (D i).sites.Nodup) (v : V) :
    (∑ e ∈ L.disjSum F with v ∈ supports P U e, fairCharge (failures P D bad) e) ≤
      incidence P D L bad F U v := by
  rw [sum_filter, sum_disjSum]
  change (∑ i ∈ L, if v ∈ rowSupport (P.row i) then
      fairCharge (failures P D bad) (.inl i) else 0) +
    (∑ j ∈ F, if v ∈ U j then fairCharge bad j else 0) ≤ _
  rw [← sum_filter, ← sum_filter, incidence]
  exact add_le_add (sum_le_sum fun i hi => local_charge_le (hn i (mem_filter.mp hi).1)) le_rfl

theorem charge_bounds
    (hn : ∀ i ∈ L, (D i).sites.Nodup)
    (hempty : ∀ j ∈ F, ¬(U j).Nonempty → bad j = ∅)
    (hτ : ∀ v, incidence P D L bad F U v ≤ τ) (hhalf : τ ≤ 1 / 2) :
    ∀ e ∈ L.disjSum F, 0 ≤ fairCharge (failures P D bad) e ∧
      fairCharge (failures P D bad) e ≤ 1 / 2 := by
  intro e he
  refine ⟨fairCharge_nonneg _ _, ?_⟩
  by_cases h : (supports P U e).Nonempty
  · obtain ⟨v, hv⟩ := h
    apply le_trans _ ((combined_incidence P bad F U hn v).trans ((hτ v).trans hhalf))
    exact single_le_sum (fun i _ => fairCharge_nonneg _ i) (mem_filter.mpr ⟨he, hv⟩)
  cases e with
  | inl i =>
    apply le_trans (local_charge_le (hn i (inl_mem_disjSum.mp he)))
    rw [zero_charge_of_no_support _ _ h]
    norm_num
  | inr j =>
    change fairCharge bad j ≤ 1 / 2
    rw [fairCharge, hempty j (inr_mem_disjSum.mp he) h, card_empty]
    norm_num

/-- Extend the local table law by any family of symmetric direct tests.
If a raw support is empty, its failure event must be empty as well. -/
theorem table_law [LinearOrder β]
    (P : Stage V I ℝ) (D : I → Plan V) (L : Finset I)
    (bad : J → Finset (Config V)) (F : Finset J) (U : J → Finset V)
    (ht : t.sites.Pairwise (· < ·)) (hp : PlanBlocks t q) (hq : Monotone q)
    (hd : ∀ i ∈ L, (D i).Inside t)
    (hl : WithinBlocks q L (fun i => rowSupport (P.row i)))
    (hr : WithinBlocks q F U)
    (hs : Localized bad F U) (hsym : SymmetricFamily bad F U)
    (hempty : ∀ j ∈ F, ¬(U j).Nonempty → bad j = ∅)
    (hrow : ∀ i ∈ L, (rowSupport (P.row i)).card ≤ B)
    (hraw : ∀ j ∈ F, (U j).card ≤ B)
    (hτ : ∀ v, incidence P D L bad F U v ≤ τ) (hτ0 : 0 ≤ τ)
    (hhalf : τ ≤ 1 / 2) (hsmall : 1 ≤ 2 * Real.exp (-(2 * τ * B))) :
    TableLaw P t D L bad F q τ := by
  have hn : ∀ i ∈ L, (D i).sites.Nodup :=
    fun i hi => inside_nodup (hd i hi) ht.nodup
  have hc := charge_bounds hn hempty hτ hhalf
  have hb : ∀ e ∈ L.disjSum F, (supports P U e).card ≤ B := by
    rintro (i | j) h
    · exact hrow i (inl_mem_disjSum.mp h)
    · exact hraw j (inr_mem_disjSum.mp h)
  have hpos : 0 < (Fintype.card (Config V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ha, hcap, hall, hsep, hiso⟩ := plan_law P ht hp hq
    (combined_localized (P := P) hn hs) (combined_symmetric hsym)
    (combined_blocks hl hr) hc (fun _ _ => (div_mul_cancel₀ _ hpos.ne').symm.le) hb
    (fun v => (combined_incidence P bad F U hn v).trans (hτ v)) hτ0 hsmall
  exact ⟨⟨ha, hall, hsep, hiso⟩, fun _ hx => (mem_accepted.mp hx).1,
    fun _ hx => (mem_accepted.mp hx).2, hcap⟩

#print axioms mem_accepted
#print axioms combined_incidence
#print axioms charge_bounds
#print axioms table_law

end StageRaw
