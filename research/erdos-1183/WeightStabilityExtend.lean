import WeightStabilityCore
import WeightedReservoirExtension

/-!
# Extending a progression through the remaining poset

Fix the strict predecessors of a reserve antichain as included. Remove
all its neighbors from the varying set, and forbid every remaining
element with an inadmissible weight together with its successors. The
result permits simultaneous prefix choices and arbitrary reserve choices.

The proof uses induction deleting a maximal element. In units of the
gcd of the reserved values, every last jump fits inside the interval
supplied by the finite reservoir. The resulting progression in the
actual support has at least as many terms as the remaining elements.
-/

set_option autoImplicit false

namespace WeightStability
open Finset WeightedPoset WeightEqual
variable {P : Type} [PartialOrder P] [Fintype P] {a : P → ℕ} {V T : Finset P}
variable {W : Finset ℕ} {c : ℕ}

theorem lower_subset_neighbors (V : Finset P) : lower V ⊆ neighbors V := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_lower.mp hx
  exact mem_neighbors.mpr ⟨y, hy, mem_linked.mpr (.inr hxy.le)⟩

theorem down_lower (V : Finset P) : Down (lower V) := by
  intro x y hy hxy
  obtain ⟨z, hz, hyz⟩ := mem_lower.mp hy
  exact mem_lower.mpr ⟨z, hz, hxy.trans_lt hyz⟩

/-- Select the elements which vary outside the reserve. The forbidden
elements already in the fixed ideal cause no further exclusions. -/
theorem remaining [DecidableEq P] (hc : Bounded P c) (V E : Finset P) :
    ∃ T : Finset P, Disjoint T (neighbors V) ∧ Disjoint T E ∧ Down (lower V ∪ T) ∧
      Fintype.card P ≤ T.card + (V.card * c + E.card * c) := by
  classical
  let T := univ.filter (fun x : P =>
    x ∉ neighbors V ∧ ∀ y ∈ E, y ≤ x → y ∈ lower V)
  have htv : Disjoint T (neighbors V) := disjoint_left.mpr
    (fun _ hx => (mem_filter.mp hx).2.1)
  refine ⟨T, htv, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hxe
    exact disjoint_left.mp htv hx (lower_subset_neighbors V
      ((mem_filter.mp hx).2.2 x hxe le_rfl))
  · intro x y hy hxy
    rcases mem_union.mp hy with hy | hy
    · exact mem_union.mpr (.inl (down_lower V hy hxy))
    obtain ⟨hn, he⟩ := (mem_filter.mp hy).2
    by_cases hx : x ∈ lower V
    · exact mem_union.mpr (.inl hx)
    refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, ?_,
      fun z hz hzx => he z hz (hzx.trans hxy)⟩))
    intro hm
    obtain ⟨z, hz, hxz⟩ := mem_neighbors.mp hm
    have hnot : ¬z ≤ x := fun h =>
      hn (mem_neighbors.mpr ⟨z, hz, mem_linked.mpr (.inl (h.trans hxy))⟩)
    exact hx (mem_lower.mpr ⟨z, hz, lt_of_le_not_ge
      ((mem_linked.mp hxz).resolve_left hnot) hnot⟩)
  · have hsub : (univ : Finset P) ⊆ T ∪ (neighbors V ∪ neighbors E) := by
      intro x _
      by_cases h : x ∈ neighbors V ∪ neighbors E
      · exact mem_union.mpr (.inr h)
      refine mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, fun hv =>
        h (mem_union.mpr (.inl hv)), ?_⟩))
      intro y hy hyx
      exact (h (mem_union.mpr (.inr (mem_neighbors.mpr
        ⟨y, hy, mem_linked.mpr (.inl hyx)⟩)))).elim
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_univ] at hh
    exact hh.trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (neighbors_card hc V) (neighbors_card hc E))) _)

section Extend
variable [DecidableEq P]

/-- Any simultaneous assignment on the reserve is compatible with a
downward-closed prefix outside its neighborhood. -/
theorem combined_support (hv : AC V) (ht : Disjoint T (neighbors V))
    (hdown : Down (lower V ∪ T)) {n : ℕ} (hn : n ∈ sums a V) :
    mass a (lower V) + mass a T + n ∈ support a := by
  obtain ⟨B, hb, rfl⟩ := mem_sums.mp hn
  have hd : Disjoint (lower V ∪ T) B := by
    apply disjoint_left.mpr
    intro x hx hxb
    rcases mem_union.mp hx with h | h
    · exact disjoint_left.mp (lower_disjoint hv) h (hb hxb)
    · exact disjoint_left.mp ht h (subset_neighbors V (hb hxb))
  have hd' := (ht.mono_right (lower_subset_neighbors V)).symm
  refine mem_image.mpr ⟨lower V ∪ T ∪ B, mem_ideals.mpr ?_, ?_⟩
  · intro x y hy hxy
    rcases mem_union.mp hy with hy | hy
    · exact mem_union.mpr (.inl (hdown hy hxy))
    rcases hxy.eq_or_lt with rfl | hlt
    · exact mem_union.mpr (.inr hy)
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_lower.mpr ⟨y, hb hy, hlt⟩))))
  · unfold mass
    rw [sum_union hd, sum_union hd']

private theorem down_remove (ht : Disjoint T (neighbors V))
    (hdown : Down (lower V ∪ T)) {x : P} (hx : x ∈ T)
    (hmax : ∀ ⦃y⦄, y ∈ T → x ≤ y → y ≤ x) :
    Down (lower V ∪ T.erase x) := by
  have hn : x ∉ lower V := fun h => disjoint_left.mp ht hx (lower_subset_neighbors V h)
  have hmax' : ∀ ⦃y⦄, y ∈ lower V ∪ T → x ≤ y → y ≤ x := by
    intro y hy hxy
    rcases mem_union.mp hy with h | h
    · exact (hn (down_lower V h hxy)).elim
    · exact hmax h hxy
  have hE : lower V ∪ T.erase x = (lower V ∪ T).erase x := by
    ext y
    by_cases he : y = x
    · simp [he, hn]
    · simp [he]
  rw [hE]
  exact down_erase hdown hmax'

/-- An interval in normalized units extends through all remaining jumps,
including the last attainable ideal weight. -/
theorem extend_interval (hv : AC V) (f : P → ℕ) {g l u : ℕ}
    (hbase : ∀ i : ℕ, l ≤ i → i ≤ u → g*i ∈ sums a V)
    (ht : Disjoint T (neighbors V)) (hdown : Down (lower V ∪ T))
    (hw : ∀ x ∈ T, a x = g*f x ∧ l + f x ≤ u + 1) :
    ∀ i : ℕ, l ≤ i → i ≤ u + mass f T → mass a (lower V) + g*i ∈ support a := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro i hli hiu
    by_cases ht' : l + mass f T ≤ i
    · have hm : mass a T = g * mass f T := by
        unfold mass
        rw [mul_sum]
        exact sum_congr rfl (fun x hx => (hw x hx).1)
      have he := combined_support hv ht hdown (hbase (i - mass f T) (by omega) (by omega))
      rw [hm, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (show mass f T ≤ i by omega)] at he
      exact he
    have hne : T.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, mass, sum_empty] at ht'
      omega
    obtain ⟨x, hx, hmax⟩ := T.exists_maximal hne
    have hj := (hw x hx).2
    have hs : mass f (T.erase x) + f x = mass f T := sum_erase_add T f hx
    exact ih _ (erase_ssubset hx) (ht.mono_left (erase_subset _ _))
      (down_remove ht hdown hx hmax) (fun y hy => hw y (mem_erase.mp hy).2) i hli (by omega)

end Extend

/-- Convert bounded sums available in the reserve to a progression
through the remaining poset. -/
theorem reserve_progression [DecidableEq P] (ha : ∀ x, 0 < a x) (hv : AC V)
    (ht : Disjoint T (neighbors V)) (hdown : Down (lower V ∪ T))
    (hw : ∀ x ∈ T, a x ∈ W) (hne : W.Nonempty) (hp : ∀ w ∈ W, 0 < w)
    {R : ℕ} (hr : WeightedReservoir.sums W R ⊆ sums a V)
    (hz : (support a).card < (R+1)^2) :
    ∃ b g : ℕ, 0 < g ∧ prog b g (T.card + 1) ⊆ support a := by
  let g := W.gcd id
  let b := W.max' hne / g
  let f := fun x => a x / g
  obtain ⟨hg, hb, _, hc, hs⟩ := WeightedReservoir.reservoir W R hne hp
  have hc' := hc.trans ((card_le_card hr).trans (sums_card_le a hv))
  obtain ⟨hd, _, _⟩ := WeightedReservoir.force_dense hc' hz
  have hbridge := WeightedReservoir.bridge hb hd
  have hbase (i : ℕ) (hl : (b-1)^2 ≤ i) (hu : i ≤ R*b) : g*i ∈ sums a V :=
    hr (hs ((Nat.sub_le _ _).trans hd) (mem_image_of_mem _
      (mem_Icc.mpr ⟨hl, hu⟩)))
  have hweight (x : P) (hx : x ∈ T) : a x = g*f x ∧ (b-1)^2 + f x ≤ R*b+1 := by
    have hx' : f x ≤ b := Nat.div_le_div_right (W.le_max' _ (hw x hx))
    exact ⟨(Nat.mul_div_cancel' (show g ∣ a x from gcd_dvd (hw x hx))).symm,
      (Nat.add_le_add_left hx' _).trans hbridge⟩
  have hsize : T.card ≤ mass f T := by
    calc
      T.card = ∑ _x ∈ T, (1 : ℕ) := by simp
      _ ≤ mass f T := by
        apply sum_le_sum
        intro x hx
        by_contra! h
        have hn := (hweight x hx).1
        rw [show f x = 0 by omega, Nat.mul_zero] at hn
        exact (ha x).ne' hn
  have hlast := extend_interval hv f hbase ht hdown hweight
  have hwidth : (b-1)^2 ≤ R*b := by
    change (b-1)^2 + b ≤ R*b+1 at hbridge
    change 0 < b at hb
    omega
  refine ⟨mass a (lower V) + g*((b-1)^2), g, hg, ?_⟩
  intro v h
  obtain ⟨i, hi, rfl⟩ := mem_prog.mp h
  rw [Nat.add_assoc, Nat.mul_comm i g, ← Nat.mul_add]
  exact hlast _ (by omega) (by omega)

#print axioms remaining
#print axioms combined_support
#print axioms extend_interval
#print axioms reserve_progression
end WeightStability
