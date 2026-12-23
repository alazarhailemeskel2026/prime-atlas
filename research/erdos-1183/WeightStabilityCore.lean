import WeightEqualAP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Comparability bounds and long progressions from isolated elements

The neighborhood of a point includes the point itself. A bound on its
size controls the cost of discarding the neighbors of a set. In a poset
with a large common-weight antichain, deleting the neighbors of its
complement leaves a class of isolated elements of this weight.

When the isolated class yields a progression covering over half the
support, every translate by an ideal on the other elements intersects
the original progression. This gives an actual progression with at
least one more term than the size of the poset.
-/

set_option autoImplicit false
namespace WeightStability
open Finset WeightedPoset WeightEqual
variable {P : Type} [PartialOrder P] [Fintype P]
variable {V U T : Finset P} {x y : P} {a : P → ℕ} {d c : ℕ}

/-- All elements comparable with x, including x. -/
noncomputable def linked (x : P) : Finset P := by
  classical
  exact univ.filter (fun y => x ≤ y ∨ y ≤ x)

theorem mem_linked : y ∈ linked x ↔ x ≤ y ∨ y ≤ x := by
  classical
  simp only [linked, mem_filter, mem_univ, true_and]

theorem self_linked (x : P) : x ∈ linked x := mem_linked.mpr (.inl le_rfl)

theorem linked_symm (h : y ∈ linked x) : x ∈ linked y :=
  mem_linked.mpr (mem_linked.mp h).symm

/-- Upper bound on the size of each closed comparability neighborhood. -/
def Bounded (P : Type) [PartialOrder P] [Fintype P] (c : ℕ) : Prop :=
  ∀ x : P, (linked x).card ≤ c

noncomputable def neighbors (V : Finset P) : Finset P := by
  classical
  exact V.biUnion linked

theorem mem_neighbors : x ∈ neighbors V ↔ ∃ y ∈ V, x ∈ linked y := by
  classical
  exact mem_biUnion

theorem subset_neighbors (V : Finset P) : V ⊆ neighbors V :=
  fun x hx => mem_neighbors.mpr ⟨x, hx, self_linked x⟩

theorem neighbors_card (hc : Bounded P c) (V : Finset P) :
    (neighbors V).card ≤ V.card * c := by
  classical
  exact card_biUnion_le_card_mul V linked c (fun x _ => hc x)

/-- Every member of V is an isolated element of the whole order. -/
def Isolated (V : Finset P) : Prop := ∀ x ∈ V, ∀ y ∈ linked x, x = y

theorem isolated_class (hc : Bounded P c) (hu : AC U) :
    ∃ V ⊆ U, Isolated V ∧ Fintype.card P ≤ V.card + (Fintype.card P - U.card) * c := by
  classical
  let T := (univ \ U)
  let V := univ \ neighbors T
  have hv : V ⊆ U := by
    intro x hx
    by_contra hu'
    exact (mem_sdiff.mp hx).2 (subset_neighbors T (mem_sdiff.mpr ⟨mem_univ _, hu'⟩))
  refine ⟨V, hv, ?_, ?_⟩
  · intro x hx y hy
    have hyu : y ∈ U := by
      by_contra hn
      exact (mem_sdiff.mp hx).2 (mem_neighbors.mpr
        ⟨y, mem_sdiff.mpr ⟨mem_univ _, hn⟩, linked_symm hy⟩)
    exact (mem_linked.mp hy).elim (hu.eq (hv hx) hyu) (hu.eq' (hv hx) hyu)
  · have h1 := card_sdiff_add_card_eq_card (subset_univ (neighbors T))
    have h2 := neighbors_card hc T
    have h3 : T.card = Fintype.card P - U.card := by
      unfold T
      rw [card_sdiff_of_subset (subset_univ U), card_univ]
    rw [card_univ] at h1
    rw [h3] at h2
    exact h1.ge.trans (Nat.add_le_add_left h2 _)

/-- A common translation embeds every small progression in the larger support. -/
theorem translate_progression {S R : Finset ℕ} {b s e k : ℕ}
    (hs : ∀ n ∈ R, s + n ∈ S) (hp : prog b e k ⊆ R) :
    prog (s + b) e k ⊆ S := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_prog.mp hv
  rw [Nat.add_assoc]
  exact hs _ (hp (mem_prog.mpr ⟨i, hi, rfl⟩))

theorem translate_card {S R : Finset ℕ} {s : ℕ} (hs : ∀ n ∈ R, s + n ∈ S) :
    R.card ≤ S.card :=
  card_le_card_of_injOn (fun n : ℕ => s + n) hs (fun _ _ _ _ h => Nat.add_left_cancel h)

omit [Fintype P] in
/-- Successive deletion of a maximal element leaves a down-set. -/
theorem down_erase [DecidableEq P] (ht : Down T) {x : P}
    (hmax : ∀ ⦃y⦄, y ∈ T → x ≤ y → y ≤ x) : Down (T.erase x) := by
  intro p q hq hpq
  obtain ⟨hn, hqt⟩ := mem_erase.mp hq
  refine mem_erase.mpr ⟨?_, ht hqt hpq⟩
  rintro rfl
  exact hn (le_antisymm (hmax hqt hpq) hpq)

/-- Every ideal disjoint from V gives a full translate of its progression. -/
theorem isolated_progression (hv : Isolated V) (he : ∀ x ∈ V, a x = d)
    (ht : Down T) (hd : Disjoint T V) :
    prog (mass a T) d (V.card + 1) ⊆ support a := by
  classical
  intro v hm
  obtain ⟨i, hi, rfl⟩ := mem_prog.mp hm
  obtain ⟨B, hb, hw⟩ := equal_mass he (Nat.lt_succ_iff.mp hi)
  refine mem_image.mpr ⟨T ∪ B, mem_ideals.mpr ?_, ?_⟩
  · intro x y hy hxy
    rcases mem_union.mp hy with hy | hy
    · exact mem_union.mpr (.inl (ht hy hxy))
    · have hyx := hv y (hb hy) x (mem_linked.mpr (.inr hxy))
      exact mem_union.mpr (.inr (hyx ▸ hy))
  · rw [← hw]
    exact sum_union (hd.mono_right hb)

/-- If two translates in a support overlap then the nonnegative
translation is a multiple of the step, bounded by the old span. -/
theorem common_step_shift {S : Finset ℕ} {m t : ℕ} (hd : 0 < d)
    (h0 : prog 0 d (m + 1) ⊆ S) (ht : prog t d (m + 1) ⊆ S)
    (hbig : S.card < 2 * (m + 1)) :
    ∃ j ≤ m, t = j * d := by
  have hn : ¬Disjoint (prog 0 d (m + 1)) (prog t d (m + 1)) := by
    intro h
    have hc := card_le_card (union_subset h0 ht)
    rw [card_union_of_disjoint h, prog_card _ hd, prog_card _ hd] at hc
    omega
  obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.mp hn
  obtain ⟨i, hi, hiw⟩ := mem_prog.mp hw
  obtain ⟨k, _, hkw⟩ := mem_prog.mp hw'
  refine ⟨i - k, by omega, ?_⟩
  rw [Nat.sub_mul]
  omega

theorem isolated_multiple (ha : ∀ x, 0 < a x) (hv : Isolated V)
    (he : ∀ x ∈ V, a x = d) (hd : 0 < d) (hbig : (support a).card < 2 * (V.card + 1))
    (ht : Down T) (htv : Disjoint T V) :
    ∃ j, T.card ≤ j ∧ j ≤ V.card ∧ mass a T = j * d := by
  classical
  have h0 : prog 0 d (V.card + 1) ⊆ support a := by
    simpa only [mass, sum_empty] using
      isolated_progression hv he (mem_ideals.mp empty_ideal) (disjoint_empty_left V)
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨j, hj, hj'⟩ :=
      common_step_shift hd h0 (isolated_progression hv he ht htv) hbig
    refine ⟨j, ?_, hj, hj'⟩
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x, hx, hmax⟩ := T.exists_maximal hne
    obtain ⟨i, hi, _, hi'⟩ := ih _ (erase_ssubset hx)
      (down_erase ht hmax) (htv.mono_left (erase_subset x T))
    have hlt := mass_strict a ha (erase_ssubset hx)
    rw [hj', hi'] at hlt
    have hij : i < j := lt_of_not_ge (fun h => hlt.not_ge (Nat.mul_le_mul_right _ h))
    rw [card_erase_of_mem hx] at hi
    omega

/-- A progression of length at least n+1 from more than half the
support in isolated equal-weight elements, with the actual step retained. -/
theorem isolated_long (ha : ∀ x, 0 < a x) (hv : Isolated V)
    (he : ∀ x ∈ V, a x = d) (hd : 0 < d) (hbig : (support a).card < 2 * (V.card + 1)) :
    prog 0 d (Fintype.card P + 1) ⊆ support a := by
  classical
  let T := univ \ V
  have htv : Disjoint T V := sdiff_disjoint
  have ht : Down T := by
    intro x y hy hxy
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hx
    have heq := hv x hx y (mem_linked.mpr (.inl hxy))
    exact (mem_sdiff.mp hy).2 (heq ▸ hx)
  have hc : T.card + V.card = Fintype.card P := by
    simpa only [card_univ] using card_sdiff_add_card_eq_card (subset_univ V)
  obtain ⟨j, hj, hj', hjm⟩ := isolated_multiple ha hv he hd hbig ht htv
  have h0 : prog 0 d (V.card + 1) ⊆ support a := by
    simpa only [mass, sum_empty] using
      isolated_progression hv he (mem_ideals.mp empty_ideal) (disjoint_empty_left V)
  intro v h
  obtain ⟨i, hi, rfl⟩ := mem_prog.mp h
  by_cases his : i ≤ V.card
  · exact h0 (mem_prog.mpr ⟨i, by omega, rfl⟩)
  · refine isolated_progression hv he ht htv (mem_prog.mpr ⟨i - j, by omega, ?_⟩)
    rw [hjm, ← Nat.add_mul, Nat.add_sub_of_le (show j ≤ i by omega), zero_add]

#print axioms isolated_class
#print axioms translate_progression
#print axioms common_step_shift
#print axioms isolated_long
end WeightStability
