import PredictableSignsStage

/-!
# Raw exclusions from the table of a row

Each table entry gives a fixed product on distinct predecessor sites.
We convert its group orientations into site amplitudes, bound the number
of raw assignments witnessing that entry, and take the finite union over
the table. An entire row can be treated as a single symmetric forbidden
event on its support. Its charge is at most four times the table length
divided by the cap. The priority list and the introduction plan of each
row can be fixed before the assignment.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PredictableSigns
open StageBudgets

variable {V I : Type}

/-- The group list in a predetermined witness has no repeated sites
when the plan and incoming history have none. -/
theorem table_nodup {r : Row V ℝ} {t : Plan V} {g G : List (List V)}
    {v : V} {ss : List Bool} (hn : (g.reverse.flatten ++ t.sites).Nodup)
    (h : (v, G, ss) ∈ r.table t g) : G.reverse.flatten.Nodup := by
  induction t generalizing g with
  | empty => simp [Row.table] at h
  | leaf u =>
    rw [Row.table] at h
    split at h
    · obtain ⟨s, _, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      rw [← he.2.1]
      exact hn.of_append_left
    · contradiction
  | snoc a d ha hd =>
    rw [Row.table, List.mem_append] at h
    rw [Plan.sites, ← List.append_assoc] at hn
    rcases h with h | h
    · exact ha hn.of_append_left h
    · exact hd (by simpa using hn) h

/-- Convert orientation choices on whole groups to amplitudes on sites.
The same amplitudes work for all configurations and all decision rules. -/
theorem weight_product [DecidableEq V] (r : Row V ℝ) (G : List (List V))
    (ss : List Bool) (hn : G.reverse.flatten.Nodup) :
    ∃ a : V → ℝ, (∀ v, -1 ≤ a v ∧ a v ≤ 1) ∧
      (∀ v, r.support v = false → a v = 0) ∧
      ∀ (g : Decision V) (x : Config V),
        r.weight (G.map (List.map (output g x))) ss = gain g a G.reverse.flatten.toFinset x := by
  induction G generalizing ss with
  | nil =>
    refine ⟨fun _ => 0, fun _ => by norm_num, fun _ _ => rfl, ?_⟩
    intro g x
    simp [Row.weight, gain]
  | cons u G ih =>
    cases ss with
    | nil =>
      refine ⟨fun _ => 0, fun _ => by norm_num, fun _ _ => rfl, ?_⟩
      intro g x
      simp [Row.weight, gain]
    | cons s ss =>
      have hcat : (u :: G).reverse.flatten = G.reverse.flatten ++ u := by simp
      rw [hcat] at hn ⊢
      obtain ⟨hd, hu, hdis⟩ := List.nodup_append'.mp hn
      obtain ⟨b, hb, hz, hg⟩ := ih ss hd
      let a := fun v => if v ∈ u then amplitude r s v else b v
      refine ⟨a, ?_, ?_, ?_⟩
      · intro v
        by_cases hv : v ∈ u
        · simpa [a, hv] using amplitude_bounds r s v
        · simpa [a, hv] using hb v
      · intro v hv
        simp [a, amplitude, hv, hz v hv]
      · intro g x
        rw [List.map_cons, Row.weight, gain_list hu, hg, List.toFinset_append]
        unfold gain
        rw [prod_union (List.disjoint_toFinset_iff_disjoint.mpr hdis), mul_comm]
        congr 1
        · apply prod_congr rfl
          intro v hv
          have hnot : v ∉ u := hdis (List.mem_toFinset.mp hv)
          simp only [a, if_neg hnot]
        · apply prod_congr rfl
          intro v hv
          simp [a, List.mem_toFinset.mp hv]

/-- A table entry evaluated before deferrals is a raw product. -/
theorem raw_table_product [DecidableEq V] {r : Row V ℝ} {t : Plan V}
    {v : V} {G : List (List V)} {ss : List Bool} (hn : t.sites.Nodup)
    (h : (v, G, ss) ∈ r.table t []) :
    ∃ a : V → ℝ, (∀ w, -1 ≤ a w ∧ a w ≤ 1) ∧
      (∀ w, r.support w = false → a w = 0) ∧
      ∀ x, r.weight (rawHistory x G) ss =
        ∏ w ∈ G.reverse.flatten.toFinset, (1 + a w * raw w x) := by
  have hd := table_nodup (by simpa using hn) h
  obtain ⟨a, ha, hz, hg⟩ := weight_product r G ss hd
  refine ⟨a, ha, hz, fun x => ?_⟩
  simpa only [rawHistory, output, gain, Z, if_true] using hg (fun _ _ => true) x

section Failures

variable [Fintype V] [LinearOrder V]

/-- The full row support also accounts for entries testing only a prefix. -/
def rowSupport (r : Row V ℝ) : Finset V := univ.filter fun v => r.support v

/-- Any strict violation in a row's table is a failure of that row. -/
def rowFailure (r : Row V ℝ) (t : Plan V) : Finset (Config V) :=
  univ.filter fun x => ¬r.rawSafe t x

/-- A single raw entry has probability at most two divided by the cap. -/
theorem entry_card {r : Row V ℝ} {t : Plan V} {v : V} {G : List (List V)}
    {ss : List Bool} (hn : t.sites.Nodup) (h : (v, G, ss) ∈ r.table t [])
    (W : Finset (Config V))
    (hw : ∀ x ∈ W, r.cap / 2 < r.weight (rawHistory x G) ss) :
    (W.card : ℝ) * (r.cap / 2) ≤ Fintype.card (Config V) := by
  obtain ⟨a, ha, _, he⟩ := raw_table_product hn h
  refine raw_witness_bound (T := G.reverse.flatten.toFinset) (a := a)
    (fun w _ => ha w) W ?_
  intro x hx
  rw [← he x]
  exact (hw x hx).le

/-- A convenient upper charge, with all orientations and pivots counted. -/
def rowCharge (r : Row V ℝ) (t : Plan V) : ℝ :=
  4 * (r.table t []).length / r.cap

/-- The local lemma's unconditional count hypothesis follows by a finite
union bound. Duplicate records may only increase the assigned charge. -/
theorem rowFailure_card (r : Row V ℝ) {t : Plan V} (hn : t.sites.Nodup) :
    2 * ((rowFailure r t).card : ℝ) ≤ rowCharge r t * Fintype.card (Config V) := by
  let D := (r.table t []).toFinset
  let E := fun e : V × List (List V) × List Bool =>
    (univ : Finset (Config V)).filter fun x => r.cap / 2 < r.weight (rawHistory x e.2.1) e.2.2
  have hsub : rowFailure r t ⊆ D.biUnion E := by
    intro x hx
    apply mem_biUnion.mpr
    by_contra hh
    apply (mem_filter.mp hx).2
    intro v G ss hm
    exact le_of_not_gt fun he => hh ⟨(v, G, ss), List.mem_toFinset.mpr hm,
      mem_filter.mpr ⟨mem_univ x, he⟩⟩
  have hp : 0 < r.cap := zero_lt_one.trans_le r.initial
  have htotal : ((rowFailure r t).card : ℝ) * (r.cap / 2) ≤
      (r.table t []).length * (Fintype.card (Config V) : ℝ) := by
    calc
      _ ≤ (∑ e ∈ D, ((E e).card : ℝ)) * (r.cap / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ r.cap / 2)
        rw [← Nat.cast_sum, Nat.cast_le]
        exact (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _e ∈ D, (Fintype.card (Config V) : ℝ) := by
        rw [sum_mul]
        refine sum_le_sum fun e he => ?_
        rcases e with ⟨v, G, ss⟩
        exact entry_card hn (List.mem_toFinset.mp he) _ (fun _ hx => (mem_filter.mp hx).2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (List.toFinset_card_le _))
          (Nat.cast_nonneg _)
  unfold rowCharge
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

/-- The failures depend only on the indicated sites. -/
theorem rowFailures_localized (r : I → Row V ℝ) (t : I → Plan V)
    {F : Finset I} (hn : ∀ i ∈ F, (t i).sites.Nodup) :
    Localized (fun i => rowFailure (r i) (t i)) F (fun i => rowSupport (r i)) := by
  intro i hi x y he hx
  refine mem_filter.mpr ⟨mem_univ y, ?_⟩
  intro hy
  apply (mem_filter.mp hx).2
  intro v G ss hm
  obtain ⟨a, _, hz, hw⟩ := raw_table_product (hn i hi) hm
  have heq : (∏ w ∈ G.reverse.flatten.toFinset, (1 + a w * raw w x)) =
      ∏ w ∈ G.reverse.flatten.toFinset, (1 + a w * raw w y) := by
    apply prod_congr rfl
    intro w _
    cases h : (r i).support w with
    | false => simp [hz w h]
    | true =>
      have hp := he w (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp [raw, hp]
  rw [hw x, heq, ← hw y]
  exact hy v G ss hm

/-- Taking the union over all orientations makes each row failure
itself invariant under simultaneous reversal. -/
theorem rowFailures_symmetric (r : I → Row V ℝ) (t : I → Plan V) (F : Finset I) :
    SymmetricFamily (fun i => rowFailure (r i) (t i)) F (fun i => rowSupport (r i)) := by
  intro i hi
  refine ⟨i, hi, rfl, ?_⟩
  intro x hx
  refine mem_filter.mpr ⟨mem_univ x, ?_⟩
  intro h
  apply (mem_filter.mp hx).2
  have he : PredictableSigns.flip (fun _ => True) x = (fun v => !(x v)) := by
    funext v
    exact if_pos trivial
  rw [he]
  exact ((r i).rawSafe_reverse (t i) x).mpr h

omit [LinearOrder V] in
/-- If a row has no support, the table is empty even if the plan
itself has many leaves. -/
theorem zero_charge_of_no_support (r : Row V ℝ) (t : Plan V)
    (h : ¬(rowSupport r).Nonempty) : rowCharge r t = 0 := by
  have hf : t.sites.filter r.support = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v _
    exact fun hv => h ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
  have hm := r.witness_count t
  rw [hf, List.length_nil, zero_mul] at hm
  simp [rowCharge, Nat.eq_zero_of_le_zero hm]

omit [Fintype V] [LinearOrder V] in
/-- A subplan of a traversal without repeated sites also has no repeats. -/
private theorem inside_nodup {t b : Plan V} (h : b.Inside t) (hn : t.sites.Nodup) :
    b.sites.Nodup := by
  induction h with
  | here => exact hn
  | earlier _ ih => exact ih (List.Nodup.of_append_left hn)
  | child _ ih => exact ih (List.Nodup.of_append_right hn)

/-- Concrete law with all raw table exclusions imposed at the chosen
introduction subplans. Only the plan geometry, block localization and
numerical size and charge hypotheses remain. The conditioned set is
nonempty and every assignment in it is raw-safe for all listed rows. -/
theorem table_law {β : Type} [LinearOrder β] [DecidableEq I]
    (P : Stage V I ℝ) {t : Plan V} {q : V → β} (D : I → Plan V) (L : Finset I)
    {τ : ℝ} {B : ℕ} (ht : t.sites.Pairwise (· < ·)) (hp : PlanBlocks t q)
    (hq : Monotone q) (hd : ∀ i ∈ L, (D i).Inside t)
    (hb : WithinBlocks q L (fun i => rowSupport (P.row i)))
    (hsize : ∀ i ∈ L, (rowSupport (P.row i)).card ≤ B)
    (hτ : ∀ v, (∑ i ∈ L with v ∈ rowSupport (P.row i), rowCharge (P.row i) (D i)) ≤ τ)
    (hτ0 : 0 ≤ τ) (hhalf : τ ≤ 1 / 2) (hsmall : 1 ≤ 2 * Real.exp (-(2 * τ * B))) :
    let A := avoid (fun i => rowFailure (P.row i) (D i)) L
    let g := P.keep t
    A.Nonempty ∧
    (∀ x ∈ A, ∀ i ∈ L, (P.row i).rawSafe (D i) x) ∧
    (∀ x ∈ A, ∀ i ∈ P.priority, ∀ s,
      gain g (amplitude (P.row i) s) t.sites.toFinset x ≤ (P.row i).cap) ∧
    (∀ (T : Finset V) (a : V → ℝ), (∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) →
      mean A (gain g a T) ≤ Real.exp (2 * τ * T.card)) ∧
    (∀ (T : Finset V) (a : V → ℝ), Set.InjOn q T → mean A (gain g a T) = 1) ∧
    (∀ (T U : Finset V) (a : V → ℝ), Isolated q T U →
      (∀ v ∈ T ∪ U, -1 ≤ a v ∧ a v ≤ 1) →
      mean A (gain g a (T ∪ U)) ≤ Real.exp (2 * τ * T.card)) := by
  have hn : ∀ i ∈ L, (D i).sites.Nodup := fun i hi => inside_nodup (hd i hi) ht.nodup
  let c := fun i => rowCharge (P.row i) (D i)
  have hc0 (i : I) : 0 ≤ c i :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (zero_le_one.trans (P.row i).initial)
  have hc : ∀ i ∈ L, 0 ≤ c i ∧ c i ≤ 1 / 2 := by
    intro i hi
    refine ⟨hc0 i, ?_⟩
    by_cases hs : (rowSupport (P.row i)).Nonempty
    · obtain ⟨v, hv⟩ := hs
      refine le_trans ?_ ((hτ v).trans hhalf)
      exact single_le_sum (f := c) (fun j _ => hc0 j) (mem_filter.mpr ⟨hi, hv⟩)
    · exact (zero_charge_of_no_support (P.row i) (D i) hs).le.trans (hτ0.trans hhalf)
  obtain ⟨ha, hmore⟩ := plan_law P ht hp hq (rowFailures_localized P.row D hn)
    (rowFailures_symmetric P.row D L) hb hc
    (fun i hi => rowFailure_card _ (hn i hi)) hsize hτ hτ0 hsmall
  refine ⟨ha, ?_, hmore⟩
  intro x hx i hi
  by_contra hh
  exact mem_avoid.mp hx i hi (mem_filter.mpr ⟨mem_univ _, hh⟩)


end Failures

#print axioms table_nodup
#print axioms weight_product
#print axioms entry_card
#print axioms rowFailure_card
#print axioms rowFailures_localized
#print axioms rowFailures_symmetric
#print axioms table_law

end PredictableSigns
