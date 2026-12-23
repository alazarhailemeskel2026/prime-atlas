import PredictableSignsWitness

/-!
# Deferred sites and the introduction block of their responsible row

The finite signing algorithm visits sites in traversal order. A site at
which the output is zero has an active product witness at its own
introduction block. When all raw witnesses there are forbidden, the same
row contains a strictly earlier deferred site in the full traversal.

This is the deterministic link used in Section 17. Only the position of
each row in the plan, the traversal order and the local raw exclusions
are required. No probabilistic estimate is assumed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns

variable {V I : Type} {P : Stage V I ℝ} {t b : Plan V} {x : Config V}
  {h k : History V} {v : V}

theorem visit_mem (p : P.Visit x t h v k) : v ∈ t.sites := by
  induction p with
  | leaf => exact List.mem_singleton_self _
  | earlier _ ih => exact List.mem_append_left _ ih
  | child _ ih => exact List.mem_append_right _ ih

theorem inside_nodup (p : b.Inside t) (ht : t.sites.Nodup) : b.sites.Nodup := by
  induction p with
  | here => exact ht
  | earlier _ ih => exact ih (List.Nodup.of_append_left ht)
  | child _ ih => exact ih (List.Nodup.of_append_right ht)

/-- The pivot visit in the full plan is also a visit in any of its
subplans containing the pivot. Everything read at entry is outside this
subplan. The equation preserves the location of any earlier deferral. -/
theorem localize (hb : b.Inside t) (ht : t.sites.Nodup)
    (hv : v ∈ b.sites) (p : P.Visit x t h v k)
    (he : ∀ o ∈ past h, o.1 ∉ b.sites) :
    ∃ z, P.Visit x b z v k ∧ (∀ o ∈ past z, o.1 ∉ b.sites) ∧
      ∃ w, past h ++ P.run x t h = past z ++ P.run x b z ++ w := by
  induction hb generalizing h with
  | here => exact ⟨h, p, he, [], by simp⟩
  | @earlier a d ha ih =>
    obtain ⟨hn, _, hd⟩ := List.nodup_append.mp ht
    cases p with
    | earlier p =>
      obtain ⟨z, hz, hf, w, hw⟩ := ih hn p he
      refine ⟨z, hz, hf, w ++ P.run x d (P.run x a h :: h), ?_⟩
      rw [Stage.run, ← List.append_assoc, hw, List.append_assoc]
    | child p => exact (hd _ (ha.mem hv) _ (visit_mem p) rfl).elim
  | @child a d hd ih =>
    obtain ⟨_, hn, ha⟩ := List.nodup_append.mp ht
    cases p with
    | earlier p => exact (ha _ (visit_mem p) _ (hd.mem hv) rfl).elim
    | child p =>
      have hp : ∀ o ∈ past (P.run x a h :: h), o.1 ∉ b.sites := by
        rw [past_cons]
        intro o ho hu
        rcases List.mem_append.mp ho with ho | ho
        · exact he o ho hu
        · have hu' : o.1 ∈ a.sites := by
            rw [← P.run_sites x a h]
            exact List.mem_map_of_mem ho
          exact ha _ hu' _ (hd.mem hu) rfl
      obtain ⟨z, hz, hf, w, hw⟩ := ih hn p hp
      exact ⟨z, hz, hf, w, by simpa only [Stage.run, past_cons, List.append_assoc] using hw⟩

variable [LinearOrder V]

/-- In a genuine run, labels together with the sitewise decisions
determine the entire output history. -/
theorem outputs_of_labels (ht : t.sites.Nodup) (g : History V)
    (hg : ∀ o ∈ past g, o ∈ P.run x t []) :
    (labels g).map (List.map (output (P.keep t) x)) = g := by
  induction g with
  | nil => rfl
  | cons u g ih =>
    rw [past_cons] at hg
    have hu : (u.map Prod.fst).map (output (P.keep t) x) = u := by
      rw [List.map_map]
      refine (List.map_congr_left ?_).trans (List.map_id u)
      intro o ho
      obtain ⟨w, _, he⟩ := List.mem_map.mp
        (show o ∈ t.sites.map (output (P.keep t) x) from by
          change o ∈ t.sites.map (fun s => (s, if P.keep t s x then some (x s) else none))
          rw [← P.run_from_keep x t ht]
          exact hg o (List.mem_append_right _ ho))
      rw [← he]
      rfl
    rw [labels_cons, List.map_cons, hu, ih (fun o ho => hg o (List.mem_append_left _ ho))]

/-- A table entry consists of the pivot, its earlier sibling groups and
the orientation in each group. -/
abbrev Entry (V : Type) := V × List (List V) × List Bool

def weight (r : Row V ℝ) (g : Decision V) (x : Config V) (e : Entry V) : ℝ :=
  r.weight (e.2.1.map (List.map (output g x))) e.2.2

def Active (r : Row V ℝ) (d : Plan V) (g : Decision V) (x : Config V) : Prop :=
  ∃ e ∈ r.table d [], r.cap / 2 < weight r g x e

/-- The identity of the row at a deferred site is read from the algorithm,
including its priority rule in the event of a tie. -/
def Responsible (P : Stage V I ℝ) (t : Plan V) (x : Config V) (v : V) (i : I) : Prop :=
  ∃ k, P.Visit x t [] v k ∧ P.blame k v = some i

theorem get_responsible (hv : v ∈ t.sites) (hdefer : P.keep t v x = false) :
    ∃ i, Responsible P t x v i := by
  rw [← P.run_sites x t []] at hv
  obtain ⟨⟨u, y⟩, hu, hv⟩ := List.mem_map.mp hv
  change u = v at hv
  subst u
  obtain ⟨a, w, hw⟩ := List.append_of_mem hu
  obtain ⟨k, p, _, hy⟩ := Stage.visit_of_split hw
  cases hi : P.blame k v with
  | some i => exact ⟨i, k, p, hi⟩
  | none =>
    have ht : P.keep t v x = true := by
      apply (retained_iff _ _).mpr
      exact ⟨a, x v, w, by simpa [hy, Stage.sign, hi] using hw⟩
    simp [hdefer] at ht

variable [Fintype V] {i : I}

omit [LinearOrder V] in
theorem Responsible.row (hi : Responsible P t x v i) :
    i ∈ P.priority ∧ v ∈ rowSupport (P.row i) := by
  obtain ⟨_, _, hb⟩ := hi
  obtain ⟨h, hs, _⟩ := P.responsible hb
  exact ⟨h, mem_filter.mpr ⟨mem_univ _, hs⟩⟩

/-- Introduction and exit data for the responsible row. The predecessor
claim is required only for a row with raw exclusions. -/
theorem Responsible.witness (hi : Responsible P t x v i)
    (ht : t.sites.Pairwise (· < ·)) (hb : b.Inside t)
    (hs : rowSupport (P.row i) ⊆ b.sites.toFinset) :
    Active (P.row i) b (P.keep t) x ∧
    ((P.row i).rawSafe b x → ∃ u ∈ rowSupport (P.row i), u < v ∧ P.keep t u x = false) := by
  have hv := List.mem_toFinset.mp (hs hi.row.2)
  obtain ⟨k, p, hk⟩ := hi
  obtain ⟨z, pz, hz, w, hw⟩ := localize hb ht.nodup hv p (by simp [past])
  change P.run x t [] = past z ++ P.run x b z ++ w at hw
  have hout : ∀ o ∈ past z, (P.row i).support o.1 = false := by
    intro o ho
    apply Bool.eq_false_iff.mpr
    intro hx
    exact hz o ho (List.mem_toFinset.mp (hs (mem_filter.mpr ⟨mem_univ _, hx⟩)))
  constructor
  · obtain ⟨_, _, g, ss, he, hm, _, hwgt⟩ := pz.local_witness hk hout
    have hg : ∀ o ∈ past g, o ∈ P.run x t [] := by
      obtain ⟨a, ha⟩ := pz.split he
      rw [hw, ha]
      exact fun _ ho => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ho))
    refine ⟨(v, labels g, ss), hm, ?_⟩
    change _ < (P.row i).weight ((labels g).map (List.map (output (P.keep t) x))) ss
    rw [outputs_of_labels ht.nodup g hg]
    exact hwgt
  · intro hsafe
    obtain ⟨a, u, c, d, hu, he⟩ := pz.raw_predecessor hk hout (hsafe v)
    have cut : P.run x t [] = (past z ++ a) ++ (u, none) :: (c ++ (v, none) :: (d ++ w)) := by
      simp only [hw, he, List.append_assoc, List.cons_append]
    refine ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, ?_, P.keep_at ht.nodup cut⟩
    rw [← P.run_sites x t [], cut, List.map_append, List.map_cons] at ht
    have h := (List.pairwise_cons.mp (List.pairwise_append.mp ht).2.1).1
    exact h v (by simp)

#print axioms localize
#print axioms get_responsible
#print axioms Responsible.witness

end StageChain
