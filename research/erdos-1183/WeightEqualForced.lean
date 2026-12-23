import WeightEqualAP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Forced assignments on a common-weight antichain

An exceptional decision on an element below the antichain omits it,
and one on an element above the antichain includes it. Both decisions
determine all memberships in the antichain that are comparable with
the element. The restriction map to the undetermined elements is
injective. Summing its cardinality bound over lighter elements gives
the factor used for the noncentral ideals in the transfer argument.
-/

set_option autoImplicit false

namespace WeightEqual
open Finset WeightedPoset

variable {P : Type} [PartialOrder P] {U I : Finset P} {x y : P}

/-- An exceptional choice forces at least one member of U. -/
def Exceptional (U : Finset P) (x : P) (I : Finset P) : Prop :=
  (x ∉ I ∧ ∃ y ∈ U, x < y) ∨ (x ∈ I ∧ ∃ y ∈ U, y < x)

theorem Exceptional.force_in (h : Exceptional U x I) (hu : AC U) (hi : Down I)
    (hy : y ∈ U) (hyx : y ≤ x) : y ∈ I := by
  rcases h with ⟨_, z, hz, hxz⟩ | ⟨hx, _⟩
  · have hyz := hyx.trans_lt hxz
    exact (hyz.ne (hu.eq hy hz hyz.le)).elim
  · exact hi hx hyx

theorem Exceptional.force_out (h : Exceptional U x I) (hu : AC U) (hi : Down I)
    (hy : y ∈ U) (hxy : x ≤ y) : y ∉ I := by
  rcases h with ⟨hx, _⟩ | ⟨_, z, hz, hzx⟩
  · exact fun h => hx (hi h hxy)
  · have hzy := hzx.trans_le hxy
    exact (hzy.ne (hu.eq hz hy hzy.le)).elim

variable [Fintype P]

/-- Family for a fixed element, without any weight assumption. -/
noncomputable def exceptionalAt (U : Finset P) (x : P) : Finset (Finset P) := by
  classical
  exact (ideals P).filter (Exceptional U x)

theorem mem_exceptionalAt : I ∈ exceptionalAt U x ↔ Down I ∧ Exceptional U x I := by
  classical
  simp only [exceptionalAt, mem_filter, mem_ideals]

/-- Recover an exceptional ideal from its trace on the complement of U
and the members of U incomparable with x. -/
theorem exceptional_trace [DecidableEq P] (hu : AC U) (x : P) :
    Set.InjOn (fun I : Finset P => I ∩ ((univ \ U) ∪ free U x))
      (exceptionalAt U x : Set (Finset P)) := by
  intro I hi J hj htr
  obtain ⟨hi, ei⟩ := mem_exceptionalAt.mp hi
  obtain ⟨hj, ej⟩ := mem_exceptionalAt.mp hj
  ext y
  have he (hy : y ∈ (univ \ U) ∪ free U x) : y ∈ I ↔ y ∈ J := by
    have hh := Finset.ext_iff.mp htr y
    simpa only [mem_inter, hy, and_true] using hh
  by_cases hy : y ∈ U
  · by_cases hle : y ≤ x
    · exact iff_of_true (ei.force_in hu hi hy hle) (ej.force_in hu hj hy hle)
    by_cases hge : x ≤ y
    · exact iff_of_false (ei.force_out hu hi hy hge) (ej.force_out hu hj hy hge)
    exact he (mem_union.mpr (.inr (mem_free.mpr ⟨hy, hge, hle⟩)))
  · exact he (mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_univ _, hy⟩)))

theorem exceptionalAt_card (hu : AC U) (x : P) :
    (exceptionalAt U x).card ≤ 2 ^ (Fintype.card P - U.card + (free U x).card) := by
  classical
  let T := (univ \ U) ∪ free U x
  have hc : (exceptionalAt U x).card ≤ T.powerset.card := by
    apply card_le_card_of_injOn (fun I => I ∩ T)
    · exact fun _ _ => mem_powerset.mpr inter_subset_right
    · exact exceptional_trace hu x
  have ht : T.card ≤ Fintype.card P - U.card + (free U x).card := by
    have h := card_union_le (univ \ U) (free U x)
    rwa [card_sdiff_of_subset (subset_univ U), card_univ] at h
  rw [card_powerset] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) ht)

variable {a : P → ℕ} {d : ℕ}

/-- Ideals counted once even if they have several exceptional elements. -/
noncomputable def exceptionalIdeals (a : P → ℕ) (U : Finset P) (d : ℕ) :
    Finset (Finset P) := by
  classical
  exact (univ.filter (fun x => a x < d)).biUnion (exceptionalAt U)

theorem mem_exceptionalIdeals :
    I ∈ exceptionalIdeals a U d ↔ Down I ∧ ∃ x, a x < d ∧ Exceptional U x I := by
  classical
  simp only [exceptionalIdeals, mem_biUnion, mem_filter, mem_univ, true_and, mem_exceptionalAt]
  constructor
  · rintro ⟨x, hx, hi, h⟩
    exact ⟨hi, x, hx, h⟩
  · rintro ⟨hi, x, hx, h⟩
    exact ⟨x, hx, hi, h⟩

/-- The assignment bound z times 2 to the power 2(z - m) for arbitrary
finite positive-integer weighted posets. -/
theorem forced_count (ha : ∀ y, 0 < a y) (hu : AC U) (he : ∀ y ∈ U, a y = d) :
    (exceptionalIdeals a U d).card ≤
      (support a).card * 2 ^ (2 * ((support a).card - U.card)) := by
  classical
  let B := univ.filter (fun x => a x < d)
  let M := 2 ^ (2 * ((support a).card - U.card))
  have hn := (support_bounds a ha).1
  have hb : B.card ≤ (support a).card := B.card_le_univ.trans (by omega)
  have hpt (x : P) (hx : x ∈ B) : (exceptionalAt U x).card ≤ M := by
    have hfree := lighter_count ha hu he (x := x) (mem_filter.mp hx).2
    refine (exceptionalAt_card hu x).trans (Nat.pow_le_pow_right (by decide) ?_)
    omega
  exact (card_biUnion_le_card_mul B (exceptionalAt U) M hpt).trans
    (Nat.mul_le_mul_right M hb)

#print axioms exceptional_trace
#print axioms exceptionalAt_card
#print axioms mem_exceptionalIdeals
#print axioms forced_count

end WeightEqual
