import WeightStabilityCore
import WeightEqual
import WeightedLevelInterval

/-!
# A reduction to bounded comparability with an adjustable loss

Give an interval of ideals the score h p^n where h is its cardinality
and n the number of undecided elements. A maximizing interval cannot
have a decision forcing many elements in one branch, since each branch
forces at least one. Taking p = 2^(-γ) charges at most γ bits per removed
element. The remaining induced order has bounded comparability and all
its ideal weights embed together in the original support.

This gives a finite alternative to counting paths in a decision tree.
Charging only for removed elements also handles supports almost filled
by one progression.
-/

set_option autoImplicit false
namespace WeightStability
open Finset WeightedPoset WeightEqual
open WeightedLevel (interval mem_interval interval_card IsGap paste_mass paste_mem_interval)
variable {P : Type} [PartialOrder P] [Fintype P]

section Split
variable [DecidableEq P] {L R : Finset P}

/-- A split of the interval at one undecided atom. The quantities i,j
count the atoms fixed by inclusion and exclusion, respectively. -/
theorem split_interval (hl : L ∈ ideals P) (hr : R ∈ ideals P) (hlr : L ⊆ R)
    (x : ↥(R \ L)) :
    ∃ A B : Finset P, ∃ i j : ℕ, A ∈ ideals P ∧ B ∈ ideals P ∧
      A ⊆ R ∧ L ⊆ B ∧ 0 < i ∧ 0 < j ∧ (linked x).card ≤ i + j ∧
      (R \ L).card = (R \ A).card + i ∧ (R \ L).card = (B \ L).card + j ∧
      (interval L R).card ≤ (interval A R).card + (interval L B).card := by
  classical
  let W := R \ L
  let D := W.filter (fun y => y ≤ x.val)
  let E := W.filter (fun y => x.val ≤ y)
  let A := L ∪ D
  let B := R \ E
  have hD : D ⊆ W := filter_subset _ _
  have hE : E ⊆ W := filter_subset _ _
  have hA : A ∈ ideals P := by
    apply mem_ideals.mpr
    intro u v hv huv
    rcases mem_union.mp hv with h | h
    · exact mem_union.mpr (.inl (mem_ideals.mp hl h huv))
    by_cases hu : u ∈ L
    · exact mem_union.mpr (.inl hu)
    have hur := mem_ideals.mp hr (mem_sdiff.mp (hD h)).1 huv
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hur, hu⟩,
      huv.trans (mem_filter.mp h).2⟩))
  have hB : B ∈ ideals P := by
    apply mem_ideals.mpr
    intro u v hv huv
    obtain ⟨hvr, hve⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨mem_ideals.mp hr hvr huv, fun hue => hve ?_⟩
    have hxv := (mem_filter.mp hue).2.trans huv
    have hvl : v ∉ L := fun h => (mem_sdiff.mp x.property).2 (mem_ideals.mp hl h hxv)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvr, hvl⟩, hxv⟩
  have har : A ⊆ R := union_subset hlr (hD.trans sdiff_subset)
  have hlb : L ⊆ B := fun _ hy =>
    mem_sdiff.mpr ⟨hlr hy, fun h => (mem_sdiff.mp (hE h)).2 hy⟩
  have hi : 0 < D.card := card_pos.mpr ⟨x.val, mem_filter.mpr ⟨x.property, le_rfl⟩⟩
  have hj : 0 < E.card := card_pos.mpr ⟨x.val, mem_filter.mpr ⟨x.property, le_rfl⟩⟩
  refine ⟨A, B, D.card, E.card, hA, hB, har, hlb, hi, hj, ?_, ?_, ?_, ?_⟩
  · have hsub : (linked x).image Subtype.val ⊆ D ∪ E := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      rcases mem_linked.mp hv with hv | hv
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨v.property, hv⟩))
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨v.property, hv⟩))
    rw [← card_image_of_injective _ (Subtype.val_injective : Function.Injective
      (@Subtype.val P (fun y => y ∈ R \ L)))]
    exact (card_le_card hsub).trans (card_union_le _ _)
  · have heq : R \ A = W \ D := by
      ext y
      simp only [W, A, mem_sdiff, mem_union]
      tauto
    rw [heq]
    exact (card_sdiff_add_card_eq_card hD).symm
  · have heq : B \ L = W \ E := by
      ext y
      simp only [W, B, mem_sdiff]
      tauto
    rw [heq]
    exact (card_sdiff_add_card_eq_card hE).symm
  · have hsub : interval L R ⊆ interval A R ∪ interval L B := by
      intro I hI
      obtain ⟨hi, hli, hir⟩ := mem_interval.mp hI
      by_cases hx : x.val ∈ I
      · refine mem_union.mpr (.inl (mem_interval.mpr ⟨hi, union_subset hli ?_, hir⟩))
        intro y hy
        exact mem_ideals.mp hi hx (mem_filter.mp hy).2
      · refine mem_union.mpr (.inr (mem_interval.mpr ⟨hi, hli, ?_⟩))
        intro y hy
        exact mem_sdiff.mpr ⟨hir hy, fun h => hx (mem_ideals.mp hi hy (mem_filter.mp h).2)⟩
    exact (card_le_card hsub).trans (card_union_le _ _)

noncomputable def score (p : ℝ) (L R : Finset P) : ℝ :=
  ((interval L R).card : ℝ) * p ^ (R \ L).card

/-- The maximum runs over actual intervals, including the whole lattice. -/
theorem best_interval (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (p : ℝ) :
    ∃ L R : Finset P, L ∈ ideals P ∧ R ∈ ideals P ∧ L ⊆ R ∧
      ∀ A B, A ∈ ideals P → B ∈ ideals P → A ⊆ B → score p A B ≤ score p L R := by
  classical
  let F := ((ideals P) ×ˢ (ideals P)).filter (fun v => v.1 ⊆ v.2)
  have hne : F.Nonempty := ⟨(∅, univ), mem_filter.mpr
    ⟨mem_product.mpr ⟨empty_ideal, full_ideal⟩, empty_subset _⟩⟩
  obtain ⟨⟨L, R⟩, hm, hmax⟩ := F.exists_max_image (fun v => score p v.1 v.2) hne
  obtain ⟨hf, hlr⟩ := mem_filter.mp hm
  obtain ⟨hl, hr⟩ := mem_product.mp hf
  exact ⟨L, R, hl, hr, hlr, fun A B ha hb hab =>
    hmax (A, B) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩)⟩

private theorem branch_bound {A B : Finset P} {p : ℝ} (hp : 0 < p)
    {i : ℕ} (hi : (R \ L).card = (B \ A).card + i)
    (hs : score p A B ≤ score p L R) :
    ((interval A B).card : ℝ) ≤ (interval L R).card * p ^ i := by
  unfold score at hs
  rw [hi, Nat.add_comm, pow_add, ← mul_assoc] at hs
  exact (mul_le_mul_iff_left₀ (pow_pos hp _)).mp hs

theorem best_bounded {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {k : ℕ} (hk : p ^ k + p < 1)
    (hl : L ∈ ideals P) (hr : R ∈ ideals P) (hlr : L ⊆ R)
    (hmax : ∀ A B, A ∈ ideals P → B ∈ ideals P → A ⊆ B → score p A B ≤ score p L R) :
    Bounded ↥(R \ L) (2 * k) := by
  intro x
  obtain ⟨A, B, i, j, ha, hb, har, hlb, hi, hj, hx, hdi, hdj, hcount⟩ :=
    split_interval hl hr hlr x
  have hleft := branch_bound hp hdi (hmax A R ha hr har)
  have hright := branch_bound hp hdj (hmax L B hl hb hlb)
  have hpos : (0 : ℝ) < (interval L R).card :=
    Nat.cast_pos.mpr (card_pos.mpr (WeightedLevel.interval_nonempty hl hlr))
  have hs : 1 ≤ p ^ i + p ^ j := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [mul_one, mul_add]
    exact (show ((interval L R).card : ℝ) ≤ (interval A R).card +
      ((interval L B).card : ℝ) by exact_mod_cast hcount).trans (add_le_add hleft hright)
  have hik : i < k := by
    by_contra! h
    have hl' := pow_le_pow_of_le_one hp.le hp'.le h
    have hr' := pow_le_of_le_one hp.le hp'.le hj.ne'
    exact hk.not_ge (hs.trans (add_le_add hl' hr'))
  have hjk : j < k := by
    by_contra! h
    have hr' := pow_le_pow_of_le_one hp.le hp'.le h
    have hl' := pow_le_of_le_one hp.le hp'.le hi.ne'
    rw [add_comm] at hs
    exact hk.not_ge (hs.trans (add_le_add hr' hl'))
  omega

theorem whole_interval (P : Type) [PartialOrder P] [Fintype P] :
    interval (∅ : Finset P) univ = ideals P := by
  ext I
  simp [mem_interval]

end Split

/-- All the ideal weights of an interval gap translate together. -/
theorem gap_support {L R W : Finset P} (a : P → ℕ)
    (hl : L ∈ ideals P) (hr : R ∈ ideals P) (hlr : L ⊆ R) (hw : IsGap L R W) :
    ∀ n ∈ support (fun x : W => a x.val), mass a L + n ∈ support a := by
  intro n hn
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hn
  exact mem_image.mpr ⟨_, (mem_interval.mp (paste_mem_interval hl hr hlr hw ht)).1,
    paste_mass hw T a⟩

/-- The count and support statements for the same residual poset. -/
structure Reduction (a : P → ℕ) (W : Finset P) (c : ℕ) (γ : ℝ) : Prop where
  bounded : Bounded ↥W c
  translate : ∃ s : ℕ, ∀ n ∈ support (fun x : W => a x.val), s + n ∈ support a
  loss : Real.logb 2 (ideals P).card ≤ Real.logb 2 (ideals W).card +
    γ * ((Fintype.card P : ℝ) - (W.card : ℝ))

private theorem score_loss {h r n q : ℕ} {γ : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hs : (h : ℝ) * ((2 : ℝ) ^ (-γ)) ^ n ≤ (r : ℝ) * ((2 : ℝ) ^ (-γ)) ^ q) :
    Real.logb 2 h ≤ Real.logb 2 r + γ * ((n : ℝ) - (q : ℝ)) := by
  have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hs
  have hb : Real.logb 2 ((2 : ℝ) ^ (-γ)) = -γ :=
    Real.logb_rpow (by norm_num) (by norm_num)
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, hb] at he
  linarith only [he]

/-- For any positive loss rate the degree bound is uniform in all
posets and weights. This reduction does not require positive weights. -/
theorem reduce (γ : ℝ) (hγ : 0 < γ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (P : Type) [PartialOrder P] [Fintype P] (a : P → ℕ),
      ∃ W : Finset P, Reduction a W c γ := by
  let p := (2 : ℝ) ^ (-γ)
  have hp : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hp' : p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hp') hp'
  have hk' : p ^ k + p < 1 := lt_sub_iff_add_lt.mp hk
  refine ⟨2*k + 1, Nat.zero_lt_succ _, ?_⟩
  intro P _ _ a
  classical
  obtain ⟨L, R, hl, hr, hlr, hmax⟩ := best_interval P p
  let W := R \ L
  have hw : IsGap L R W := fun _ => mem_sdiff
  have hm := best_bounded hp hp' hk' hl hr hlr hmax
  refine ⟨W, fun x => (hm x).trans (Nat.le_succ _), ⟨mass a L, gap_support a hl hr hlr hw⟩, ?_⟩
  have hs := hmax ∅ univ empty_ideal full_ideal (empty_subset _)
  unfold score at hs
  rw [whole_interval, sdiff_empty, card_univ, interval_card hl hr hlr hw] at hs
  exact score_loss (card_pos.mpr ⟨∅, empty_ideal⟩) (card_pos.mpr ⟨∅, empty_ideal⟩) hs

#print axioms split_interval
#print axioms best_bounded
#print axioms gap_support
#print axioms reduce
end WeightStability
