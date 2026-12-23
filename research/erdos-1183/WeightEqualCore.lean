import WeightedPoset
import Mathlib.Order.Antichain

/-!
# Matching and subset sums in a finite weighted poset

This module gives the finite counting statements behind the equal-weight
antichain lemma. Removing disjoint comparable pairs from the poset leaves
an antichain, with at most three choices per pair in an ideal. The subset
sums of any antichain occur together after translation in the support of
the whole poset. Each weight above the minimum contributes two new sums.

The poset, ideal family, support and positive natural weights are those
of `WeightedPoset`. No assumption on the shape of the poset is needed.
-/

set_option autoImplicit false

namespace WeightEqual
open Finset WeightedPoset
variable {P : Type}

/-- The antichain relation on an enumerated set of elements. -/
abbrev AC [PartialOrder P] (U : Finset P) : Prop :=
  IsAntichain (· ≤ ·) (U : Set P)

section Matching
variable [PartialOrder P] [DecidableEq P]

/-- A maximal matching recorded by the successive removal of comparable
pairs. The unpaired set is an antichain, which certifies maximality. -/
inductive Matching : Finset P → Finset P → ℕ → Prop
  | stop (U : Finset P) (h : AC U) : Matching U U 0
  | pair {x y : P} {S U : Finset P} {r : ℕ}
      (hx : x ∉ S) (hy : y ∉ S) (hxy : x < y)
      (rest : Matching S U r) : Matching (insert x (insert y S)) U (r + 1)

/-- Repeatedly choose a strict comparison in the remaining set. -/
theorem matching_exists (S : Finset P) : ∃ U r, Matching S U r := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ x ∈ S, ∃ y ∈ S, x < y
    · obtain ⟨x, hx, y, hy, hxy⟩ := h
      have hy' := mem_erase.mpr ⟨hxy.ne.symm, hy⟩
      have ht : (S.erase x).erase y ⊂ S :=
        (erase_ssubset hy').trans (erase_ssubset hx)
      obtain ⟨U, r, hm⟩ := ih _ ht
      have hn : x ∉ (S.erase x).erase y := fun hx' =>
        (mem_erase.mp (mem_erase.mp hx').2).1 rfl
      have hp := Matching.pair hn (notMem_erase y _) hxy hm
      rw [insert_erase hy', insert_erase hx] at hp
      exact ⟨U, r + 1, hp⟩
    · refine ⟨S, 0, .stop S ?_⟩
      intro x hx y hy hne hle
      exact h ⟨x, hx, y, hy, lt_of_le_of_ne hle hne⟩

theorem Matching.size {S U : Finset P} {r : ℕ} (h : Matching S U r) :
    AC U ∧ S.card = U.card + 2 * r := by
  induction h with
  | stop U hu => exact ⟨hu, by simp⟩
  | pair hx hy hxy _ ih =>
    refine ⟨ih.1, ?_⟩
    rw [card_insert_of_notMem (by simp [hxy.ne, hx]), card_insert_of_notMem hy]
    omega

variable [Fintype P]

/-- Restrictions of all ideals to an arbitrary subset of the poset. -/
noncomputable def traces (S : Finset P) : Finset (Finset P) :=
  (ideals P).image (fun I => I ∩ S)

omit [PartialOrder P] [Fintype P] in
private theorem trace_insert {I : Finset P} (S : Finset P) (x : P) (hx : x ∈ I) :
    I ∩ insert x S = insert x (I ∩ S) := by
  ext y
  simp only [mem_inter, mem_insert]
  by_cases he : y = x
  · simp [he, hx]
  · simp [he]

omit [PartialOrder P] [Fintype P] in
private theorem trace_skip {I : Finset P} (S : Finset P) (x : P) (hx : x ∉ I) :
    I ∩ insert x S = I ∩ S := by
  ext y
  simp only [mem_inter, mem_insert]
  by_cases he : y = x
  · simp [he, hx]
  · simp [he]

/-- Membership on a pair in increasing order is one of 00, 10, 11. -/
theorem trace_pair (S : Finset P) {x y : P} (hxy : x < y) :
    (traces (insert x (insert y S))).card ≤ 3 * (traces S).card := by
  let A := traces S
  let B := A.image (fun T => insert x T)
  let C := A.image (fun T => insert x (insert y T))
  have hsub : traces (insert x (insert y S)) ⊆ (A ∪ B) ∪ C := by
    intro T ht
    obtain ⟨I, hi, rfl⟩ := mem_image.mp ht
    have ha : I ∩ S ∈ A := mem_image_of_mem (fun I => I ∩ S) hi
    by_cases hy : y ∈ I
    · have hx := mem_ideals.mp hi hy hxy.le
      rw [trace_insert _ _ hx, trace_insert _ _ hy]
      exact mem_union.mpr (.inr (mem_image.mpr ⟨_, ha, rfl⟩))
    · refine mem_union.mpr (.inl ?_)
      by_cases hx : x ∈ I
      · rw [trace_insert _ _ hx, trace_skip _ _ hy]
        exact mem_union.mpr (.inr (mem_image.mpr ⟨_, ha, rfl⟩))
      · rw [trace_skip _ _ hx, trace_skip _ _ hy]
        exact mem_union.mpr (.inl ha)
  have hb : B.card ≤ A.card := card_image_le
  have hc : C.card ≤ A.card := card_image_le
  have ht := (card_le_card hsub).trans (card_union_le (A ∪ B) C)
  have hu := card_union_le A B
  change _ ≤ 3 * A.card
  omega

/-- The unpaired elements have at most two choices each. -/
theorem Matching.count {S U : Finset P} {r : ℕ} (h : Matching S U r) :
    (traces S).card ≤ 3 ^ r * 2 ^ U.card := by
  induction h with
  | stop U _ =>
    rw [pow_zero, one_mul, ← card_powerset]
    apply card_le_card
    intro T ht
    obtain ⟨I, _, rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr inter_subset_right
  | pair _ _ hxy _ ih =>
    rw [pow_succ', mul_assoc]
    exact (trace_pair _ hxy).trans (Nat.mul_le_mul_left _ ih)

end Matching

/-- Simultaneous matching and assignment bounds on the whole poset. -/
theorem matching_antichain (P : Type) [PartialOrder P] [Fintype P] :
    ∃ U : Finset P, ∃ r : ℕ, AC U ∧ Fintype.card P = U.card + 2 * r ∧
      (ideals P).card ≤ 3 ^ r * 2 ^ U.card := by
  classical
  obtain ⟨U, r, hm⟩ := matching_exists (univ : Finset P)
  refine ⟨U, r, hm.size.1, by simpa only [card_univ] using hm.size.2, ?_⟩
  simpa [traces] using hm.count

section Subsets

/-- Distinct subset sums, counting zero. -/
def sums (a : P → ℕ) (U : Finset P) : Finset ℕ :=
  U.powerset.image (mass a)

theorem mem_sums {a : P → ℕ} {U : Finset P} {s : ℕ} :
    s ∈ sums a U ↔ ∃ T ⊆ U, mass a T = s := by
  simp only [sums, mem_image, mem_powerset]

theorem sums_mono (a : P → ℕ) {V U : Finset P} (h : V ⊆ U) :
    sums a V ⊆ sums a U := by
  intro s hs
  obtain ⟨T, ht, rfl⟩ := mem_sums.mp hs
  exact mem_sums.mpr ⟨T, ht.trans h, rfl⟩

theorem sums_le {a : P → ℕ} {U : Finset P} {s : ℕ} (h : s ∈ sums a U) :
    s ≤ mass a U := by
  obtain ⟨T, ht, rfl⟩ := mem_sums.mp h
  exact mass_mono a ht

variable [PartialOrder P] [Fintype P]

/-- Include every strict predecessor to make all choices on U available. -/
noncomputable def lower (U : Finset P) : Finset P := by
  classical
  exact univ.filter (fun x => ∃ y ∈ U, x < y)

theorem mem_lower {x : P} {U : Finset P} :
    x ∈ lower U ↔ ∃ y ∈ U, x < y := by
  classical
  simp [lower]

theorem lower_disjoint {U : Finset P} (hu : AC U) : Disjoint (lower U) U := by
  apply disjoint_left.mpr
  intro x hx hxu
  obtain ⟨y, hy, hxy⟩ := mem_lower.mp hx
  exact hxy.ne (hu.eq hxu hy hxy.le)

theorem lower_ideal [DecidableEq P] {U T : Finset P} (ht : T ⊆ U) :
    lower U ∪ T ∈ ideals P := by
  apply mem_ideals.mpr
  intro x y hy hxy
  rcases mem_union.mp hy with hy | hy
  · obtain ⟨z, hz, hyz⟩ := mem_lower.mp hy
    exact mem_union.mpr (.inl (mem_lower.mpr ⟨z, hz, hxy.trans_lt hyz⟩))
  · rcases hxy.eq_or_lt with rfl | h
    · exact mem_union.mpr (.inr hy)
    · exact mem_union.mpr (.inl (mem_lower.mpr ⟨y, ht hy, h⟩))

theorem antichain_ideal_count {U : Finset P} (hu : AC U) :
    2 ^ U.card ≤ (ideals P).card := by
  classical
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun T => lower U ∪ T)
  · intro T ht
    exact lower_ideal (mem_powerset.mp ht)
  · intro T ht V hv he
    ext x
    by_cases hx : x ∈ lower U
    · have hn : x ∉ U := disjoint_left.mp (lower_disjoint hu) hx
      exact iff_of_false (fun h => hn (mem_powerset.mp ht h)) (fun h => hn (mem_powerset.mp hv h))
    · have := Finset.ext_iff.mp he x
      simpa only [mem_union, hx, false_or] using this

/-- All subset sums occur after the same translation. -/
theorem translated_sums (a : P → ℕ) {U : Finset P} (hu : AC U) :
    (sums a U).image (fun t => mass a (lower U) + t) ⊆ support a := by
  classical
  intro s hs
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
  obtain ⟨T, hT, rfl⟩ := mem_sums.mp ht
  refine mem_image.mpr ⟨_, lower_ideal hT, ?_⟩
  exact sum_union ((lower_disjoint hu).mono_right hT)

theorem sums_card_le (a : P → ℕ) {U : Finset P} (hu : AC U) :
    (sums a U).card ≤ (support a).card := by
  have h := card_le_card (translated_sums a hu)
  rwa [card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)] at h

end Subsets

/-- A finite arithmetic progression with natural start, step and number of terms. -/
def prog (b d k : ℕ) : Finset ℕ :=
  (range k).image (fun j => b + j * d)

theorem mem_prog {b d k x : ℕ} : x ∈ prog b d k ↔ ∃ j < k, b + j * d = x := by
  simp only [prog, mem_image, mem_range]

theorem prog_card (b : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) : (prog b d k).card = k := by
  have hi : Function.Injective (fun j : ℕ => b + j * d) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  rw [prog, card_image_of_injective _ hi, card_range]

section EqualSums
variable {a : P → ℕ} {U : Finset P} {d : ℕ}

/-- Subsets of each prescribed cardinality realize all the indicated sums. -/
theorem equal_mass (he : ∀ x ∈ U, a x = d) {i : ℕ} (hi : i ≤ U.card) :
    ∃ T ⊆ U, mass a T = i * d := by
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq hi
  refine ⟨T, ht, ?_⟩
  calc
    mass a T = ∑ _x ∈ T, d := sum_congr rfl (fun x hx => he x (ht hx))
    _ = i * d := by simp [hc]

theorem equal_sums (he : ∀ x ∈ U, a x = d) :
    prog 0 d (U.card + 1) ⊆ sums a U := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_prog.mp hv
  rw [zero_add]
  exact mem_sums.mpr (equal_mass he (Nat.lt_succ_iff.mp hj))

/-- Removing a weight larger than the minimum loses at least two sums.
Those two sums are the full weight and the full weight less the minimum. -/
theorem two_sums [DecidableEq P] (ha : ∀ x, 0 < a x)
    {x y : P} (hx : x ∈ U) (hy : y ∈ U) (hxy : a x < a y) :
    (sums a (U.erase y)).card + 2 ≤ (sums a U).card := by
  have ex : mass a (U.erase x) + a x = mass a U := sum_erase_add U a hx
  have ey : mass a (U.erase y) + a y = mass a U := sum_erase_add U a hy
  have hp := ha x
  have hn : mass a (U.erase x) ∉ sums a (U.erase y) := fun h => by
    have := sums_le h
    omega
  have hn' : mass a U ∉ insert (mass a (U.erase x)) (sums a (U.erase y)) := by
    intro h
    rcases mem_insert.mp h with h | h
    · omega
    · have := sums_le h
      omega
  have hsub : insert (mass a U) (insert (mass a (U.erase x)) (sums a (U.erase y))) ⊆
      sums a U := by
    apply insert_subset (mem_sums.mpr ⟨U, Subset.rfl, rfl⟩)
    exact insert_subset (mem_sums.mpr ⟨_, erase_subset _ _, rfl⟩)
      (sums_mono a (erase_subset _ _))
  have h := card_le_card hsub
  rwa [card_insert_of_notMem hn', card_insert_of_notMem hn] at h

/-- The minimum weight occurs at least twice the size of U plus one,
less the number of distinct subset sums. -/
theorem minimum_count (ha : ∀ x, 0 < a x) {x : P} (hx : x ∈ U)
    (hmin : ∀ y ∈ U, a x ≤ a y) :
    2 * U.card + 1 ≤ (sums a U).card + (U.filter (fun y => a y = a x)).card := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : ∀ y ∈ U, a y = a x
    · have hf : U.filter (fun y => a y = a x) = U := filter_eq_self.mpr he
      have hl := card_le_card (equal_sums he)
      rw [prog_card _ (ha x)] at hl
      rw [hf]
      omega
    · obtain ⟨y, hy, hn⟩ : ∃ y ∈ U, a y ≠ a x := by
        by_contra hh
        exact he fun y hy => by
          by_contra hn
          exact hh ⟨y, hy, hn⟩
      have hxy : a x < a y := lt_of_le_of_ne (hmin _ hy) hn.symm
      have hx' := mem_erase.mpr ⟨ne_of_apply_ne a hxy.ne, hx⟩
      have hprev := ih _ (erase_ssubset hy) hx' (fun z hz => hmin z (mem_erase.mp hz).2)
      have hh := two_sums ha hx hy hxy
      have hf : (U.erase y).filter (fun z => a z = a x) =
          U.filter (fun z => a z = a x) := by
        ext z
        by_cases heq : z = y
        · simp [heq, hn]
        · simp [heq]
      rw [hf, card_erase_of_mem hy] at hprev
      omega

/-- Extract the minimum-weight class of an antichain. -/
theorem minimum_antichain [PartialOrder P] [Fintype P]
    (ha : ∀ x, 0 < a x) (hu : AC U) (hne : U.Nonempty) :
    ∃ V ⊆ U, ∃ d : ℕ, 0 < d ∧ AC V ∧ (∀ x ∈ V, a x = d) ∧
      2 * U.card + 1 ≤ (support a).card + V.card := by
  obtain ⟨x, hx, hmin⟩ := U.exists_min_image a hne
  let V := U.filter (fun y => a y = a x)
  have hv : V ⊆ U := filter_subset _ _
  refine ⟨V, hv, a x, ha x, hu.subset hv, fun y hy => (mem_filter.mp hy).2, ?_⟩
  exact (minimum_count ha hx hmin).trans (Nat.add_le_add_right (sums_card_le a hu) _)

end EqualSums

#print axioms matching_antichain
#print axioms antichain_ideal_count
#print axioms translated_sums
#print axioms minimum_antichain

end WeightEqual
