import WeightedDeletion

/-!
# One-site changes of the masked optimum

This is the application of the deletion lemma at the end of
"Deleting an unavailable rank". A problem fixes finitely many possible
ranks, a finite shift mask, a real width bound, and an optional penalty
for the total cost of the atom weights. Taking the multiplier zero gives
the unpenalized size optimum.

The optimization ranges over all finite weighted posets satisfying the
tests, with the empty choice at score zero. The maximum is attained and
changing one site changes its value by at most twice the size of the
mask times the cube of the width bound.
-/

set_option autoImplicit false
noncomputable section

namespace WeightedDeletion
open Finset WeightedPoset

/-- The eligible sites Y are varied separately. -/
structure Problem where
  ranks : Finset ℤ
  mask : Finset ℤ
  cap : ℝ
  cap_nonneg : 0 ≤ cap
  cost : ℕ → ℝ
  admissible : Admissible cost
  multiplier : ℝ
  multiplier_nonneg : 0 ≤ multiplier

namespace Problem
variable (G : Problem)

section Candidates
variable {P : Type} [PartialOrder P] [Fintype P]

structure Valid (Y : Set ℤ) (a : P → ℕ) (s : ℤ) : Prop where
  positive : ∀ p, 0 < a p
  bound : (width (ideals P) : ℝ) ≤ G.cap
  allowed : ∀ I ∈ ideals P, rank s a I ∈ G.ranks
  tests : ∀ I ∈ ideals P, ∀ w ∈ G.mask, rank s a I + w ∈ Y

def score (a : P → ℕ) : ℝ :=
  ((ideals P).card : ℝ) - G.multiplier * ∑ p, G.cost (a p)

end Candidates

inductive Feasible (Y : Set ℤ) : ℝ → Prop where
  | empty : Feasible Y 0
  | model {P : Type} [PartialOrder P] [Fintype P] {a : P → ℕ} {s : ℤ}
      (h : G.Valid Y a s) : Feasible Y (G.score a)

/-- The maximum possible difference of two allowed ranks bounds the
    sum of all weights, even when the ranks can be negative. -/
def span : ℕ := G.ranks.sup (fun s => G.ranks.sup (fun z => (z - s).toNat))

theorem mass_le_span {P : Type} [PartialOrder P] [Fintype P] {a : P → ℕ}
    {s : ℤ} {Y : Set ℤ} (h : G.Valid Y a s) : mass a univ ≤ G.span := by
  have hs : s ∈ G.ranks := by simpa [rank, mass] using h.allowed _ empty_ideal
  have ht := h.allowed _ full_ideal
  have he : mass a univ = (rank s a univ - s).toNat := by unfold rank; omega
  rw [he]
  exact (Finset.le_sup (f := fun z => (z - s).toNat) ht).trans
    (Finset.le_sup (f := fun y => G.ranks.sup (fun z => (z - y).toNat)) hs)

/-- Keep a separate index for each atom so that repeated weights count
    with their full multiplicity. -/
private def labels (n : ℕ) : Finset (Fin n × ℕ) := univ ×ˢ range (n + 1)

private def possibleCosts (n : ℕ) : Finset ℝ := by
  classical
  exact (labels n).powerset.image (fun S => ∑ x ∈ S, G.cost x.2)

private theorem cost_mem {P : Type} [Fintype P] (a : P → ℕ) {n : ℕ}
    (hp : Fintype.card P ≤ n) (hw : mass a univ ≤ n) :
    (∑ p, G.cost (a p)) ∈ G.possibleCosts n := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Fin n) from hp.trans (Fintype.card_fin n).ge)
  let f := fun p : P => (e p, a p)
  have hinj : Function.Injective f := fun _ _ h => e.injective (congrArg Prod.fst h)
  have hs : univ.image f ⊆ labels n := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    have h := (mass_mono a (subset_univ {p})).trans hw
    have ha : a p ≤ n := by simpa [mass] using h
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le ha)⟩
  apply mem_image.mpr
  refine ⟨univ.image f, mem_powerset.mpr hs, ?_⟩
  rw [sum_image hinj.injOn]

/-- A finite superset of all attainable scores, independent of Y. -/
private def possibleScores : Finset ℝ := by
  classical
  exact insert 0 ((range (2 ^ G.span + 1)).biUnion fun k =>
    (G.possibleCosts G.span).image (fun c => (k : ℝ) - G.multiplier * c))

private theorem score_mem {Y : Set ℤ} {v : ℝ} (h : G.Feasible Y v) :
    v ∈ G.possibleScores := by
  classical
  cases h with
  | empty => exact mem_insert_self _ _
  | @model P ord fin a s h =>
    have hm := G.mass_le_span h
    have hp : Fintype.card P ≤ G.span := by
      simpa only [card_univ] using (card_le_mass a h.positive univ).trans hm
    have hc : (ideals P).card ≤ 2 ^ G.span :=
      (support_bounds a h.positive).2.2.trans (pow_le_pow_right₀ (by decide) hp)
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨_, mem_range.mpr (Nat.lt_succ_of_le hc), mem_image.mpr ⟨_,
        G.cost_mem a hp hm, rfl⟩⟩)

/-- Zero is always available. Finitely many scores suffice to take a maximum. -/
theorem maximum_exists (Y : Set ℤ) :
    ∃ v, G.Feasible Y v ∧ ∀ w, G.Feasible Y w → w ≤ v := by
  classical
  let D := G.possibleScores.filter (G.Feasible Y)
  have hz : (0 : ℝ) ∈ D := mem_filter.mpr ⟨G.score_mem (.empty (Y := Y)), .empty⟩
  obtain ⟨v, hv, hmax⟩ := D.exists_max_image id ⟨0, hz⟩
  exact ⟨v, (mem_filter.mp hv).2, fun w hw => hmax w (mem_filter.mpr ⟨G.score_mem hw, hw⟩)⟩

def optimum (Y : Set ℤ) : ℝ := Classical.choose (G.maximum_exists Y)

theorem attained (Y : Set ℤ) : G.Feasible Y (G.optimum Y) :=
  (Classical.choose_spec (G.maximum_exists Y)).1

theorem le_optimum {Y : Set ℤ} {v : ℝ} (h : G.Feasible Y v) : v ≤ G.optimum Y :=
  (Classical.choose_spec (G.maximum_exists Y)).2 v h

theorem optimum_nonneg (Y : Set ℤ) : 0 ≤ G.optimum Y := G.le_optimum .empty

/-- All ranks that can test the single site d. -/
def affected (d : ℤ) := G.mask.image (fun w => d - w)

def allowance : ℝ := (G.mask.card : ℝ) * (2 * G.cap ^ 3)

private theorem cubic_nonneg : 0 ≤ 2 * G.cap ^ 3 :=
  mul_nonneg zero_le_two (pow_nonneg G.cap_nonneg _)

theorem allowance_nonneg : 0 ≤ G.allowance :=
  mul_nonneg (Nat.cast_nonneg _) G.cubic_nonneg

variable {X Y : Set ℤ} {d : ℤ}

private theorem survivor_valid {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {a : P → ℕ} {s : ℤ} {F : Finset (Finset P)} (h : G.Valid X a s)
    (hxy : ∀ z, z ≠ d → z ∈ X → z ∈ Y)
    (hf : Survivors a s (G.affected d) F) (hne : F.Nonempty) :
    G.Valid Y (merged (coordinates F) a) (shifted (coordinates F) a s) := by
  have hr := hf.representation hne
  have him (I : Finset (Atom F)) (hi : I ∈ ideals (Atom F)) :
      (coordinates F).put I ∈ F :=
    (show (coordinates F).family ⊆ F from le_of_eq hr.family.symm)
      (mem_image_of_mem (coordinates F).put hi)
  refine ⟨hr.positive, ?_, ?_, ?_⟩
  · have hw := hr.widths.le.trans hf.width_le
    exact (Nat.cast_le.mpr hw).trans h.bound
  · intro I hi
    rw [hr.ranks]
    exact h.allowed _ (hf.subset (him I hi))
  · intro I hi w hw
    rw [hr.ranks]
    refine hxy _ ?_ (h.tests _ (hf.subset (him I hi)) _ hw)
    intro he
    exact hf.avoids _ (him I hi) (mem_image.mpr ⟨w, hw, by omega⟩)

/-- Transfer one model, retaining the penalty bound if it survives.
    When it disappears, its old score is bounded by the number of losses. -/
private theorem transfer_model {P : Type} [PartialOrder P] [Fintype P]
    {a : P → ℕ} {s : ℤ} (h : G.Valid X a s)
    (hxy : ∀ z, z ≠ d → z ∈ X → z ∈ Y) :
    G.score a ≤ G.optimum Y + G.allowance := by
  classical
  obtain ⟨F, hf, hdel⟩ := delete_ranks a h.positive s (G.affected d) h.bound
  have hz : (G.affected d).card ≤ G.mask.card := card_image_le
  have hl : ((ideals P \ F).card : ℝ) ≤ G.allowance :=
    hdel.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) G.cubic_nonneg)
  have hc : ((ideals P).card : ℝ) ≤ (F.card : ℝ) + G.allowance := by
    have he := congrArg (fun n : ℕ => (n : ℝ)) (card_sdiff_add_card_eq_card hf.subset)
    simp only [Nat.cast_add] at he
    rw [← he, add_comm]
    exact add_le_add le_rfl hl
  rcases F.eq_empty_or_nonempty with he | hne
  · have hp : 0 ≤ G.multiplier * ∑ p, G.cost (a p) :=
      mul_nonneg G.multiplier_nonneg
        (sum_nonneg (fun p _ => G.admissible.nonneg _ (h.positive p)))
    have hc' : ((ideals P).card : ℝ) ≤ G.allowance := by simpa [he] using hc
    exact (sub_le_self _ hp).trans (hc'.trans (le_add_of_nonneg_left (G.optimum_nonneg Y)))
  · have hr := hf.representation hne
    have hv := G.survivor_valid h hxy hf hne
    have hv' := G.le_optimum (Feasible.model hv)
    have hcost := mul_le_mul_of_nonneg_left (hr.costs G.cost G.admissible) G.multiplier_nonneg
    calc
      G.score a ≤ ((F.card : ℝ) + G.allowance) -
          G.multiplier * ∑ q, G.cost (merged (coordinates F) a q) := sub_le_sub hc hcost
      _ = G.score (merged (coordinates F) a) + G.allowance := by
          rw [score, hr.sizes, add_sub_right_comm]
      _ ≤ G.optimum Y + G.allowance := add_le_add hv' le_rfl

theorem transfer (hxy : ∀ z, z ≠ d → z ∈ X → z ∈ Y) :
    G.optimum X ≤ G.optimum Y + G.allowance := by
  have hv := G.attained X
  generalize G.optimum X = v at hv ⊢
  cases hv with
  | empty => exact add_nonneg (G.optimum_nonneg _) G.allowance_nonneg
  | model h => exact G.transfer_model h hxy

/-- Changing one site's availability changes the optimum by at most
    2 times the mask size times the cube of the width bound. -/
theorem one_site (hxy : ∀ z, z ≠ d → (z ∈ X ↔ z ∈ Y)) :
    |G.optimum X - G.optimum Y| ≤ (G.mask.card : ℝ) * (2 * G.cap ^ 3) := by
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_iff_le_add'.mpr (G.transfer (d := d) (fun z h => (hxy z h).mp)),
    sub_le_iff_le_add'.mpr (G.transfer (d := d) (fun z h => (hxy z h).mpr))⟩

#print axioms maximum_exists
#print axioms one_site

end Problem
end WeightedDeletion
