import WeightStabilitySharpGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting ideals with central and extreme traces

For a trace T on the common-weight antichain U, use the endpoints
from the progression argument to bound its fiber. The central traces
together contribute at most 2^(l-1). For the two tails of the Boolean
lattice use the elementary binomial estimate with factor 1/4, written
as a squared inequality of natural numbers. No rounding of half-integer
exponents or real logarithm is needed.
-/

set_option autoImplicit false
namespace WeightStabilitySharp
open Finset WeightedPoset WeightEqual
variable {P : Type}

section Tails

/-- The smaller tail under a cardinality threshold. -/
def small (U : Finset P) (r : ℕ) : Finset (Finset P) :=
  U.powerset.filter (fun T => T.card < r)

theorem small_weighted (U : Finset P) (r : ℕ) :
    (small U r).card * 4^U.card ≤ 4^r * 5^U.card := by
  have hs : small U r ⊆ U.powerset := filter_subset _ _
  have htotal : ∑ T ∈ U.powerset, 4^(U.card - T.card) = (5 : ℕ)^U.card := by
    simpa only [one_pow, one_mul, show (1:ℕ)+4 = 5 by decide] using
      sum_pow_mul_eq_add_pow (1 : ℕ) 4 U
  calc
    _ = ∑ _T ∈ small U r, 4^U.card := by simp
    _ ≤ ∑ T ∈ small U r, 4^r * 4^(U.card - T.card) := by
      apply sum_le_sum
      intro T ht
      have h := (mem_filter.mp ht).2
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^r * ∑ T ∈ small U r, 4^(U.card - T.card) := (mul_sum _ _ _).symm
    _ ≤ 4^r * ∑ T ∈ U.powerset, 4^(U.card - T.card) :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
    _ = _ := by rw [htotal]

/-- Squared version of |small| ≤ 2^(m/2+2r), using 5² ≤ 32. -/
theorem small_square (U : Finset P) (r : ℕ) :
    (small U r).card^2 ≤ 2^(U.card+4*r) := by
  have h := Nat.pow_le_pow_left (small_weighted U r) 2
  rw [mul_pow, mul_pow] at h
  have h25 : ((5:ℕ)^U.card)^2 ≤ (2^5)^U.card := by
    rw [← pow_mul, Nat.mul_comm U.card 2, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply (mul_le_mul_iff_left₀ (show 0 < ((4:ℕ)^U.card)^2 by
    exact Nat.pow_pos (Nat.pow_pos (by decide)))).mp
  calc
    _ ≤ (4^r)^2 * (5^U.card)^2 := h
    _ ≤ (4^r)^2 * (2^5)^U.card := Nat.mul_le_mul_left _ h25
    _ = _ := by
      rw [show (4:ℕ) = 2^2 by decide]
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring

variable [DecidableEq P]

/-- The upper tail is the image under complementation within U. -/
def outer (U : Finset P) (r : ℕ) : Finset (Finset P) :=
  small U r ∪ (small U r).image (fun T => U \ T)

def middle (U : Finset P) (r : ℕ) : Finset (Finset P) :=
  U.powerset.filter (fun T => r ≤ T.card ∧ r ≤ (U \ T).card)

theorem trace_cases {U T : Finset P} (r : ℕ) (ht : T ⊆ U) :
    T ∈ middle U r ∨ T ∈ outer U r := by
  by_cases hl : T.card < r
  · exact .inr (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_powerset.mpr ht, hl⟩)))
  by_cases hh : (U \ T).card < r
  · refine .inr (mem_union.mpr (.inr (mem_image.mpr
      ⟨U \ T, mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, hh⟩, ?_⟩)))
    ext y
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.byContradiction (fun hn => h.2 ⟨h.1, hn⟩),
      fun h => ⟨ht h, fun hn => hn.2 h⟩⟩
  exact .inl (mem_filter.mpr ⟨mem_powerset.mpr ht, le_of_not_gt hl, le_of_not_gt hh⟩)

/-- Each outer trace is charged the full Boolean count on the complement
of U. The hypothesis leaves one bit for adding this to the central sum. -/
theorem outer_cost (U : Finset P) (r N l : ℕ)
    (hsize : U.card + 4*r + 2*N + 2 ≤ 2*(l-1)) :
    (outer U r).card * 2^N ≤ 2^(l-1) := by
  have hcard : (outer U r).card ≤ 2 * (small U r).card := by
    unfold outer
    refine (card_union_le _ _).trans ?_
    rw [two_mul]
    exact Nat.add_le_add_left card_image_le _
  have hs : ((outer U r).card * 2^N)^2 ≤ (2^(l-1))^2 := by
    calc
      _ ≤ (2*(small U r).card * 2^N)^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hcard) _
      _ = 2^2 * (small U r).card^2 * (2^N)^2 := by rw [mul_pow, mul_pow]
      _ ≤ 2^2 * 2^(U.card+4*r) * (2^N)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (small_square U r))
      _ = 2^(U.card + 4*r + 2*N + 2) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ 2^(2*(l-1)) := Nat.pow_le_pow_right (by decide) hsize
      _ = _ := by rw [Nat.mul_comm 2 (l-1), pow_mul]
  exact le_of_not_gt (fun h => hs.not_gt (Nat.pow_lt_pow_left h (by decide)))

end Tails

section Traces
variable [PartialOrder P] [Fintype P] [DecidableEq P]
variable {U T I : Finset P} {a : P → ℕ} {d b g l : ℕ}

noncomputable def fiber (U T : Finset P) : Finset (Finset P) :=
  (ideals P).filter (fun I => I ∩ U = T)

theorem mem_fiber : I ∈ fiber U T ↔ Down I ∧ I ∩ U = T := by
  simp only [fiber, mem_filter, mem_ideals]

omit [PartialOrder P] [Fintype P] in
private theorem variable_count {F : Finset (Finset P)} (A V : Finset P)
    (h : ∀ I ∈ F, A ⊆ I ∧ I \ A ⊆ V) : F.card ≤ 2 ^ V.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun I => I \ A)
  · exact fun I hi => mem_powerset.mpr (h I hi).2
  · intro I hi J hj e
    exact (sdiff_union_of_subset (h I hi).1).symm.trans
      ((congrArg (fun T => T ∪ A) e).trans (sdiff_union_of_subset (h J hj).1))

theorem fiber_crude (U T : Finset P) :
    (fiber U T).card ≤ 2^(Fintype.card P - U.card) := by
  have hc := variable_count (F := fiber U T) T (univ \ U) (by
    intro I hi
    rw [← (mem_fiber.mp hi).2]
    refine ⟨inter_subset_left, ?_⟩
    intro x hx
    obtain ⟨hxi, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => hn (mem_inter.mpr ⟨hxi, h⟩)⟩)
  rwa [card_sdiff_of_subset (subset_univ U), card_univ] at hc

/-- The trace determines both extreme ideals, regardless of the weights. -/
theorem fiber_interval (h : I ∈ fiber U T) :
    bottomTrace T ⊆ I ∧ I ⊆ topTrace (U \ T) := by
  obtain ⟨hi, he⟩ := mem_fiber.mp h
  have ht : T ⊆ I := he ▸ inter_subset_left
  constructor
  · intro x hx
    rcases mem_bottomTrace.mp hx with hx | hx
    · obtain ⟨y, hy, hxy⟩ := mem_lower.mp hx
      exact hi (ht hy) hxy.le
    · exact ht hx
  · intro x hx
    apply mem_topTrace.mpr
    intro y hy hyx
    obtain ⟨hyu, hn⟩ := mem_sdiff.mp hy
    exact hn (he ▸ mem_inter.mpr ⟨hi hx hyx, hyu⟩)

theorem fiber_sharp (U T : Finset P) :
    (fiber U T).card ≤ 2^(undecided T (U \ T)).card := by
  apply variable_count (bottomTrace T)
  intro I hi
  obtain ⟨hlo, hhi⟩ := fiber_interval hi
  exact ⟨hlo, fun _ hx => mem_undecided.mpr ⟨hhi (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩⟩

/-- Sum the sharp estimate over all central traces. -/
theorem middle_count (ha : ∀ x, 0 < a x) (hu : AC U) (hd : 0 < d)
    (he : ∀ y ∈ U, a y = d) (hp : Longest (support a) b g l) :
    ((middle U ((support a).card - U.card)).biUnion (fiber U)).card ≤ 2^(l-1) := by
  let r := (support a).card - U.card
  have hlen := hp.2.2 _ _ _ hd (equal_progression hu he)
  have hcard : (middle U r).card ≤ 2^U.card :=
    (card_le_card (filter_subset _ _)).trans (card_powerset _).le
  have hpt (T : Finset P) (ht : T ∈ middle U r) : (fiber U T).card ≤ 2^(l-1-U.card) := by
    obtain ⟨hs, ht', hr'⟩ := mem_filter.mp ht
    have ht0 := mem_powerset.mp hs
    have hsum := card_sdiff_add_card_eq_card ht0
    have hbound := central_span ha hu hd he hp ht0 sdiff_subset sdiff_disjoint.symm
      (by omega) ht' hr'
    exact (fiber_sharp U T).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (middle U r).card * 2^(l-1-U.card) := card_biUnion_le_card_mul _ _ _ hpt
    _ ≤ 2^U.card * 2^(l-1-U.card) := Nat.mul_le_mul_right _ hcard
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (show U.card ≤ l-1 by omega)]

/-- A purely finite sufficient condition for the bound h ≤ 2^l.
The condition is stated using the actual antichain and support sizes. -/
theorem count_of_antichain (ha : ∀ x, 0 < a x) (hu : AC U) (hd : 0 < d)
    (he : ∀ y ∈ U, a y = d) (hp : Longest (support a) b g l)
    (hsize : (support a).card + 5*((support a).card - U.card) + 2 ≤ 2*l) :
    (ideals P).card ≤ 2^l := by
  let r := (support a).card - U.card
  let M := (middle U r).biUnion (fiber U)
  let E := (outer U r).biUnion (fiber U)
  have hcov : ideals P ⊆ M ∪ E := by
    intro I hi
    have h : I ∈ fiber U (I ∩ U) := mem_fiber.mpr ⟨mem_ideals.mp hi, rfl⟩
    rcases trace_cases r (show I ∩ U ⊆ U from inter_subset_right) with ht | ht
    · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨_, ht, h⟩))
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨_, ht, h⟩))
  have hn := (support_bounds a ha).1
  have hm := U.card_le_univ
  have hs : U.card + 4*r + 2*(Fintype.card P - U.card) + 2 ≤ 2*(l-1) := by
    unfold r
    omega
  have hM : M.card ≤ 2^(l-1) := middle_count ha hu hd he hp
  have hE : E.card ≤ 2^(l-1) :=
    (card_biUnion_le_card_mul (outer U r) _ _ (fun T _ => fiber_crude U T)).trans
      (outer_cost _ _ _ _ hs)
  calc
    _ ≤ M.card + E.card := (card_le_card hcov).trans (card_union_le M E)
    _ ≤ 2^(l-1) + 2^(l-1) := Nat.add_le_add hM hE
    _ = 2^l := by rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ l by omega)]

end Traces

#print axioms small_square
#print axioms outer_cost
#print axioms fiber_interval
#print axioms fiber_sharp
#print axioms middle_count
#print axioms count_of_antichain
end WeightStabilitySharp
