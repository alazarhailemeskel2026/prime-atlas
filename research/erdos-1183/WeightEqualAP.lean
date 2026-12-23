import WeightEqualCore

/-!
# Progression overlap and the decisions of lighter elements

Two progressions occupying more than five sixths of a finite support of
size at least two have the same step. We prove this for natural supports
and arbitrary integer translates. The remaining results apply it to the
unshifted support of a finite poset with positive natural weights.

A lighter element incomparable with many members of a common-weight
antichain generates two long progressions in distinct residues. Counting
one of them outside the original progression bounds the number of free
members, which will control the count of exceptional decisions.
-/

set_option autoImplicit false

namespace WeightEqual
open Finset WeightedPoset

section Overlap

private theorem multiple_gap {i j d : ℕ} (h : i * d < j * d) :
    i * d + d ≤ j * d := by
  have hij : i < j := lt_of_not_ge (fun hj => h.not_ge (Nat.mul_le_mul_right d hj))
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right d (Nat.succ_le_of_lt hij)

/-- Distinct terms have distance at least the step. -/
theorem prog_spacing {b d n x y : ℕ} (hx : x ∈ prog b d n) (hy : y ∈ prog b d n)
    (hlt : x < y) : x + d ≤ y := by
  obtain ⟨i, _, rfl⟩ := mem_prog.mp hx
  obtain ⟨j, _, rfl⟩ := mem_prog.mp hy
  have := multiple_gap (show i * d < j * d by omega)
  omega

/-- Common indices in the progression of smaller step are never adjacent.
The set of indices and its shift by one fit disjointly in a range of
length m + 1. -/
theorem overlap_bound {a b d e m n : ℕ} (hd : 0 < d) (hde : d < e) :
    2 * (prog a d m ∩ prog b e n).card ≤ m + 1 := by
  let f := fun j : ℕ => a + j * d
  let K := (range m).filter (fun j => f j ∈ prog b e n)
  have hi : prog a d m ∩ prog b e n ⊆ K.image f := by
    intro x hx
    obtain ⟨hx, hy⟩ := mem_inter.mp hx
    obtain ⟨i, him, rfl⟩ := mem_prog.mp hx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr him, hy⟩, rfl⟩
  have hc := (card_le_card hi).trans card_image_le
  have hdj : Disjoint K (K.image Nat.succ) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj'
    have heq : f i.succ = f i + d := by simp only [f, Nat.succ_mul, Nat.add_assoc]
    have hg := prog_spacing (mem_filter.mp hi).2 (mem_filter.mp hj).2 (by omega)
    omega
  have hsub : K ∪ K.image Nat.succ ⊆ range (m + 1) := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact mem_range.mpr ((mem_range.mp (mem_filter.mp hj).1).trans (Nat.lt_succ_self m))
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (mem_filter.mp hi).1))
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hdj, card_image_of_injective _ Nat.succ_injective,
    card_range] at hh
  omega

private theorem overlap_not_lt {S : Finset ℕ} {a b d e m n z : ℕ}
    (hz : 2 ≤ z) (hs : S.card ≤ z) (hd : 0 < d) (he : 0 < e)
    (ha : prog a d m ⊆ S) (hb : prog b e n ⊆ S)
    (hm : 5 * z < 6 * m) (hn : 5 * z < 6 * n) : ¬ d < e := by
  intro hde
  have hi := overlap_bound (a := a) (b := b) (m := m) (n := n) hd hde
  have hu := (card_le_card (union_subset ha hb)).trans hs
  have hsum := card_union_add_card_inter (prog a d m) (prog b e n)
  have hm' := (card_le_card ha).trans hs
  rw [prog_card _ hd, prog_card _ he] at hsum
  rw [prog_card _ hd] at hm'
  omega

/-- The ambient cardinality may be replaced by any upper bound z. -/
theorem overlap {S : Finset ℕ} {a b d e m n z : ℕ}
    (hz : 2 ≤ z) (hs : S.card ≤ z) (hd : 0 < d) (he : 0 < e)
    (ha : prog a d m ⊆ S) (hb : prog b e n ⊆ S)
    (hm : 5 * z < 6 * m) (hn : 5 * z < 6 * n) : d = e := by
  exact le_antisymm (le_of_not_gt (overlap_not_lt hz hs he hd hb ha hn hm))
    (le_of_not_gt (overlap_not_lt hz hs hd he ha hb hm hn))

/-- Integer starts allow shifts of either sign. -/
def zprog (b : ℤ) (d k : ℕ) : Finset ℤ :=
  (range k).image (fun j => b + ((j * d : ℕ) : ℤ))

private theorem normalize_prog {S : Finset ℤ} {a u : ℤ} {d m : ℕ}
    (hu : u ≤ a) (h : zprog a d m ⊆ S) :
    prog (a - u).toNat d m ⊆ S.image (fun x => (x - u).toNat) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_prog.mp hv
  refine mem_image.mpr ⟨a + ((i * d : ℕ) : ℤ),
    h (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩), ?_⟩
  omega

/-- Equality of the steps of two long progressions in a finite set of integers. -/
theorem overlap_int {S : Finset ℤ} {a b : ℤ} {d e m n : ℕ}
    (hz : 2 ≤ S.card) (hd : 0 < d) (he : 0 < e)
    (ha : zprog a d m ⊆ S) (hb : zprog b e n ⊆ S)
    (hm : 5 * S.card < 6 * m) (hn : 5 * S.card < 6 * n) : d = e :=
  overlap hz card_image_le hd he (normalize_prog (min_le_left a b) ha)
    (normalize_prog (min_le_right a b) hb) hm hn

/-- The comparison is with every progression of positive step. -/
def Longest (S : Finset ℕ) (a d k : ℕ) : Prop :=
  0 < d ∧ prog a d k ⊆ S ∧ ∀ b e n, 0 < e → prog b e n ⊆ S → n ≤ k

theorem longest_exists (S : Finset ℕ) : ∃ a d k, Longest S a d k := by
  classical
  let F := (range (S.card + 1)).filter (fun k => ∃ a d, 0 < d ∧ prog a d k ⊆ S)
  have hz : 0 ∈ F := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _), 0, 1, Nat.zero_lt_one, ?_⟩
    simp [prog]
  obtain ⟨k, hk, hmax⟩ := F.exists_max_image id ⟨_, hz⟩
  obtain ⟨a, d, hd, hs⟩ := (mem_filter.mp hk).2
  refine ⟨a, d, k, hd, hs, ?_⟩
  intro b e n he hsub
  have hc := card_le_card hsub
  rw [prog_card _ he] at hc
  exact hmax n (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc), b, e, he, hsub⟩)

end Overlap

section Antichain
variable {P : Type} [PartialOrder P] [Fintype P]
variable {a : P → ℕ} {d : ℕ} {U : Finset P}

/-- The progression starts at the weight of the strict predecessors of U. -/
theorem equal_progression (hu : AC U) (he : ∀ y ∈ U, a y = d) :
    prog (mass a (lower U)) d (U.card + 1) ⊆ support a := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_prog.mp hv
  have hs := mem_sums.mpr (equal_mass he (Nat.lt_succ_iff.mp hi))
  exact translated_sums a hu (mem_image.mpr ⟨_, hs, rfl⟩)

theorem longest_step {b e k : ℕ} (hu : AC U) (hne : U.Nonempty)
    (hd : 0 < d) (he : ∀ y ∈ U, a y = d)
    (hl : 5 * (support a).card < 6 * (U.card + 1))
    (hmax : Longest (support a) b e k) : d = e := by
  have hp := equal_progression hu he
  have hk := hmax.2.2 _ _ _ hd hp
  have hc := card_le_card hp
  rw [prog_card _ hd] at hc
  have := card_pos.mpr hne
  exact overlap (by omega) le_rfl hd hmax.1 hp hmax.2.1 hl (by omega)

/-- Elements of U which are incomparable with x. -/
noncomputable def free (U : Finset P) (x : P) : Finset P := by
  classical
  exact U.filter (fun y => ¬x ≤ y ∧ ¬y ≤ x)

omit [Fintype P] in
theorem mem_free {x y : P} : y ∈ free U x ↔ y ∈ U ∧ ¬x ≤ y ∧ ¬y ≤ x := by
  classical
  simp only [free, mem_filter]

omit [Fintype P] in
theorem free_insert [DecidableEq P] (hu : AC U) (x : P) : AC (insert x (free U x)) := by
  have hv : AC (free U x) := hu.subset (fun _ hy => (mem_free.mp hy).1)
  unfold AC
  rw [coe_insert]
  exact hv.insert (fun _ hy _ => (mem_free.mp hy).2.2)
    (fun _ hy _ => (mem_free.mp hy).2.1)

/-- Adding x or leaving it out gives two progressions with the same
step and initial terms differing by the weight of x. -/
theorem paired_progressions (hu : AC U) (he : ∀ y ∈ U, a y = d) (x : P) :
    ∃ b, prog b d ((free U x).card + 1) ⊆ support a ∧
      prog (b + a x) d ((free U x).card + 1) ⊆ support a := by
  classical
  let V := free U x
  let W := insert x V
  let b := mass a (lower W)
  have hv : ∀ y ∈ V, a y = d := fun y hy => he y (mem_free.mp hy).1
  have hw : AC W := free_insert hu x
  have hvw : V ⊆ W := subset_insert _ _
  have hx : x ∉ V := fun hm => (mem_free.mp hm).2.1 le_rfl
  refine ⟨b, ?_, ?_⟩
  · intro v h
    obtain ⟨i, hi, rfl⟩ := mem_prog.mp h
    have hs := sums_mono a hvw (mem_sums.mpr (equal_mass hv (Nat.lt_succ_iff.mp hi)))
    exact translated_sums a hw (mem_image.mpr ⟨_, hs, rfl⟩)
  · intro v h
    obtain ⟨i, hi, rfl⟩ := mem_prog.mp h
    obtain ⟨T, ht, hmass⟩ := equal_mass hv (Nat.lt_succ_iff.mp hi)
    have hs : a x + i * d ∈ sums a W := by
      refine mem_sums.mpr ⟨insert x T, insert_subset_insert x ht, ?_⟩
      rw [mass, sum_insert (show x ∉ T from fun h => hx (ht h))]
      exact congrArg (a x + ·) hmass
    rw [Nat.add_assoc]
    exact translated_sums a hw (mem_image.mpr ⟨_, hs, rfl⟩)

private theorem disjoint_one {b c d u m n : ℕ} (hp : 0 < u) (hu : u < d) :
    Disjoint (prog c d m) (prog b d n) ∨
    Disjoint (prog c d m) (prog (b + u) d n) := by
  by_cases h : Disjoint (prog c d m) (prog b d n)
  · exact .inl h
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp h
  refine .inr (disjoint_left.mpr ?_)
  intro w hw hw'
  obtain ⟨i, _, hi⟩ := mem_prog.mp hv
  obtain ⟨j, _, hj⟩ := mem_prog.mp hv'
  obtain ⟨k, _, hk⟩ := mem_prog.mp hw
  obtain ⟨l, _, hl⟩ := mem_prog.mp hw'
  have hx : (i + l) * d < (k + j) * d := by
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hg := multiple_gap hx
  rw [Nat.add_mul, Nat.add_mul] at hg
  omega

/-- A stronger form of the incomparability estimate with the two
initial terms retained in the count. -/
theorem lighter_count (ha : ∀ y, 0 < a y) (hu : AC U) (he : ∀ y ∈ U, a y = d)
    {x : P} (hx : a x < d) :
    U.card + 1 + ((free U x).card + 1) ≤ (support a).card := by
  have hd := (ha x).trans hx
  have hbase := equal_progression hu he
  obtain ⟨b, hb, hb'⟩ := paired_progressions hu he x
  have aux (t : ℕ) (ht : prog t d ((free U x).card + 1) ⊆ support a)
      (hdj : Disjoint (prog (mass a (lower U)) d (U.card + 1))
        (prog t d ((free U x).card + 1))) := by
    have hh := card_le_card (union_subset hbase ht)
    rw [card_union_of_disjoint hdj, prog_card _ hd, prog_card _ hd] at hh
    exact hh
  exact (disjoint_one (ha x) hx).elim (aux b hb) (aux (b + a x) hb')

theorem lighter_incomparable (ha : ∀ y, 0 < a y) (hu : AC U) (he : ∀ y ∈ U, a y = d)
    {x : P} (hx : a x < d) :
    (free U x).card ≤ (support a).card - U.card - 1 := by
  have := lighter_count ha hu he hx
  omega

end Antichain

#print axioms overlap_bound
#print axioms overlap_int
#print axioms longest_exists
#print axioms equal_progression
#print axioms longest_step
#print axioms lighter_incomparable

end WeightEqual
