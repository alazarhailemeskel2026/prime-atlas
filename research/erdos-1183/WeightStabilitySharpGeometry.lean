import WeightStabilityCore
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Endpoint progressions for central antichain traces

Fix an antichain U of m points of weight d and a trace T of an ideal on
U. Write R for the complement of T in U. If T and R each have at least
z - m points, every undecided element outside U has weight at least d.

There are three progressions of step d. The first starts at the weight
of the strict predecessors of T, the middle one comes from U, and the
last ends at the greatest weight obtained by varying R. The two end
progressions intersect the middle one. Their combined span proves that
the longest progression has at least m + w + 1 terms, where w is the
number of undecided elements. This statement does not assume a small
deficit or any bound on comparability.
-/

set_option autoImplicit false
namespace WeightStabilitySharp
open Finset WeightedPoset WeightEqual

section Splicing
variable {S : Finset ℕ} {a b c d m n : ℕ}

/-- Consecutive translates with enough common support align in units of d. -/
theorem align (hd : 0 < d) (hab : a ≤ b) (ha : prog a d (m+1) ⊆ S)
    (hb : prog b d (n+1) ⊆ S) (hz : S.card < (m+1)+(n+1)) :
    ∃ j ≤ m, b = a + j*d := by
  have hx : ¬ Disjoint (prog a d (m+1)) (prog b d (n+1)) := by
    intro h
    have hh := card_le_card (union_subset ha hb)
    rw [card_union_of_disjoint h, prog_card _ hd, prog_card _ hd] at hh
    omega
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp hx
  obtain ⟨i, hi, hi'⟩ := mem_prog.mp hv
  obtain ⟨j, _, hj⟩ := mem_prog.mp hv'
  refine ⟨i-j, by omega, ?_⟩
  rw [Nat.sub_mul]
  omega

theorem splice (ha : prog a d (m+1) ⊆ S) (hb : prog b d (n+1) ⊆ S)
    {j : ℕ} (hj : j ≤ m) (he : b = a + j*d) :
    prog a d (j+n+1) ⊆ S := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_prog.mp hv
  by_cases h : i ≤ m
  · exact ha (mem_prog.mpr ⟨i, by omega, rfl⟩)
  · refine hb (mem_prog.mpr ⟨i-j, by omega, ?_⟩)
    rw [he, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (show j ≤ i by omega)]

/-- Account for all the free coordinates by the span of two endpoints. -/
theorem span_bound {r s w f g l : ℕ} (hp : Longest S f g l)
    (hd : 0 < d) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : prog a d (r+1) ⊆ S) (hb : prog b d (m+1) ⊆ S) (hc : prog c d (s+1) ⊆ S)
    (hr : S.card - m ≤ r) (hs : S.card - m ≤ s) (hm : r + s = m)
    (hw : a + (r+w)*d ≤ c) : m + w + 1 ≤ l := by
  obtain ⟨i, hi, hbi⟩ := align hd hab ha hb (by omega)
  obtain ⟨j, hj, hcj⟩ := align hd hbc hb hc (by omega)
  have hfull := splice ha (splice hb hc hj hcj) hi hbi
  have hlen := hp.2.2 _ _ _ hd hfull
  rw [hcj, hbi, Nat.add_assoc, ← Nat.add_mul] at hw
  have hsize : r+w ≤ i+j := (mul_le_mul_iff_left₀ hd).mp (Nat.le_of_add_le_add_left hw)
  omega

end Splicing

variable {P : Type} [PartialOrder P] [Fintype P]
variable {U T R : Finset P} {a : P → ℕ} {d b g l : ℕ} {x : P}

/-- Smallest ideal with trace T. -/
noncomputable def bottomTrace (T : Finset P) : Finset P := by
  classical
  exact lower T ∪ T

/-- The largest ideal omitting R. -/
noncomputable def topTrace (R : Finset P) : Finset P := by
  classical
  exact univ.filter (fun y => ∀ v ∈ R, ¬v ≤ y)

/-- Outside the antichain, these coordinates can vary with a fixed trace. -/
noncomputable def undecided (T R : Finset P) : Finset P := by
  classical
  exact topTrace R \ bottomTrace T

theorem mem_bottomTrace : x ∈ bottomTrace T ↔ x ∈ lower T ∨ x ∈ T := by
  classical
  exact mem_union

theorem mem_topTrace : x ∈ topTrace R ↔ ∀ v ∈ R, ¬v ≤ x := by
  classical
  simp only [topTrace, mem_filter, mem_univ, true_and]

theorem mem_undecided : x ∈ undecided T R ↔ x ∈ topTrace R ∧ x ∉ bottomTrace T := by
  classical
  exact mem_sdiff

theorem lower_subset_top (hu : AC U) (hr : R ⊆ U) : lower U ⊆ topTrace R := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_lower.mp hx
  apply mem_topTrace.mpr
  intro v hv hvx
  have hvy := hvx.trans_lt hxy
  exact hvy.ne (hu.eq (hr hv) hy hvy.le)

theorem lower_mono (ht : T ⊆ U) : lower T ⊆ lower U := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_lower.mp hx
  exact mem_lower.mpr ⟨y, ht hy, hxy⟩

theorem trace_ordered (hu : AC U) (ht : T ⊆ U) (hr : R ⊆ U) (htr : Disjoint T R) :
    bottomTrace T ⊆ topTrace R := by
  intro x hx
  rcases mem_bottomTrace.mp hx with h | h
  · exact lower_subset_top hu hr (lower_mono ht h)
  · apply mem_topTrace.mpr
    intro v hv hvx
    have he := hu.eq (hr hv) (ht h) hvx
    exact disjoint_left.mp htr h (he ▸ hv)

/-- An undecided element is incomparable with all of one of the two sides. -/
theorem free_side (hu : AC U) (ht : T ⊆ U) (hr : R ⊆ U) (htr : Disjoint T R)
    (hx : x ∈ undecided T R) : T ⊆ free U x ∨ R ⊆ free U x := by
  obtain ⟨hx', hn⟩ := mem_undecided.mp hx
  by_cases he : ∃ y ∈ T, y ≤ x
  · obtain ⟨y, hy, hyx⟩ := he
    refine .inr ?_
    intro z hz
    refine mem_free.mpr ⟨hr hz, ?_, mem_topTrace.mp hx' z hz⟩
    intro hxz
    have hyz := hu.eq (ht hy) (hr hz) (hyx.trans hxz)
    exact disjoint_left.mp htr hy (hyz.symm ▸ hz)
  · refine .inl ?_
    intro y hy
    have hny : ¬y ≤ x := fun h => he ⟨y, hy, h⟩
    refine mem_free.mpr ⟨ht hy, ?_, hny⟩
    exact fun h => hn (mem_bottomTrace.mpr (.inl
      (mem_lower.mpr ⟨y, hy, lt_of_le_not_ge h hny⟩)))

theorem undecided_heavy (ha : ∀ x, 0 < a x) (hu : AC U) (he : ∀ y ∈ U, a y = d)
    (ht : T ⊆ U) (hr : R ⊆ U) (htr : Disjoint T R)
    (hts : (support a).card - U.card ≤ T.card)
    (hrs : (support a).card - U.card ≤ R.card) :
    ∀ x ∈ undecided T R, d ≤ a x := by
  intro x hx
  by_contra! h
  have hc := lighter_count ha hu he h
  rcases free_side hu ht hr htr hx with hs | hs <;> have := card_le_card hs <;> omega

/-- Add arbitrary elements of R at the top of the interval. -/
theorem top_progression (hr : AC R) (he : ∀ y ∈ R, a y = d) :
    prog (mass a (topTrace R)) d (R.card+1) ⊆ support a := by
  classical
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_prog.mp hv
  obtain ⟨B, hb, hw⟩ := equal_mass he (Nat.lt_succ_iff.mp hi)
  have hd : Disjoint (topTrace R) B :=
    disjoint_left.mpr (fun y hy h => mem_topTrace.mp hy y (hb h) le_rfl)
  refine mem_image.mpr ⟨topTrace R ∪ B, mem_ideals.mpr ?_, ?_⟩
  · intro x y hy hxy
    rcases mem_union.mp hy with h | h
    · exact mem_union.mpr (.inl (mem_topTrace.mpr
        (fun z hz hzx => mem_topTrace.mp h z hz (hzx.trans hxy))))
    rcases hxy.eq_or_lt with rfl | hlt
    · exact mem_union.mpr (.inr h)
    · exact mem_union.mpr (.inl (lower_subset_top hr Subset.rfl
        (mem_lower.mpr ⟨y, hb h, hlt⟩)))
  · rw [← hw]
    exact sum_union hd

theorem trace_mass (hu : AC U) (he : ∀ y ∈ U, a y = d)
    (ht : T ⊆ U) (hr : R ⊆ U) (htr : Disjoint T R)
    (hh : ∀ x ∈ undecided T R, d ≤ a x) :
    mass a (lower T) + (T.card + (undecided T R).card)*d ≤ mass a (topTrace R) := by
  classical
  have hlo : mass a (bottomTrace T) = mass a (lower T) + T.card*d := by
    have hm : mass a T = T.card*d := by
      calc
        _ = ∑ _y ∈ T, d := sum_congr rfl (fun y hy => he y (ht hy))
        _ = _ := by simp
    rw [← hm]
    exact sum_union (lower_disjoint (hu.subset ht))
  have hm : (undecided T R).card * d ≤ mass a (undecided T R) := by
    calc
      _ = ∑ _y ∈ undecided T R, d := by simp
      _ ≤ _ := sum_le_sum hh
  have hs : mass a (undecided T R) + mass a (bottomTrace T) = mass a (topTrace R) :=
    sum_sdiff (trace_ordered hu ht hr htr)
  rw [Nat.add_mul]
  omega

/-- The maximum number of choices on the unspecified coordinates can
be charged to the span of a single progression. -/
theorem central_span (ha : ∀ x, 0 < a x) (hu : AC U) (hd : 0 < d)
    (he : ∀ y ∈ U, a y = d) (hp : Longest (support a) b g l)
    (ht : T ⊆ U) (hr : R ⊆ U) (htr : Disjoint T R)
    (hsize : T.card + R.card = U.card)
    (hts : (support a).card - U.card ≤ T.card)
    (hrs : (support a).card - U.card ≤ R.card) :
    U.card + (undecided T R).card + 1 ≤ l := by
  have hh := undecided_heavy ha hu he ht hr htr hts hrs
  exact span_bound hp hd (mass_mono a (lower_mono ht))
    (mass_mono a (lower_subset_top hu hr))
    (equal_progression (hu.subset ht) (fun x hx => he x (ht hx)))
    (equal_progression hu he)
    (top_progression (hu.subset hr) (fun x hx => he x (hr hx)))
    hts hrs hsize (trace_mass hu he ht hr htr hh)

#print axioms align
#print axioms splice
#print axioms span_bound
#print axioms undecided_heavy
#print axioms top_progression
#print axioms central_span
end WeightStabilitySharp
