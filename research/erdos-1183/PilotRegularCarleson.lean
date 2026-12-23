import PilotRegularWeak

/-!
# A discrete Carleson embedding for interval minima

The local length bound for arbitrary subfamilies implies a bound for
interval minima against any nonnegative weight. Splitting an interval
at a point of least weight replaces integration of superlevel sets.
The argument includes repeated intervals and arbitrary real costs. The
unweighted combinatorial length bound is an input.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

variable {α : Type} {T : Finset α} {J : α → Finset ℤ} {C : ℝ}

/-- A family is indexed, allowing several occurrences of one interval. -/
structure Carleson (T : Finset α) (J : α → Finset ℤ) (C : ℝ) : Prop where
  convex : ∀ i ∈ T, ∀ u ∈ J i, ∀ v ∈ J i, Icc u v ⊆ J i
  bound : ∀ S ⊆ T, ∀ a b : ℤ, (∀ i ∈ S, J i ⊆ Icc a b) →
    (∑ i ∈ S, ((J i).card : ℝ)) ≤ C * (Icc a b).card

theorem Carleson.restrict (hc : Carleson T J C) {S : Finset α} (h : S ⊆ T) :
    Carleson S J C :=
  ⟨fun i hi => hc.convex i (h hi), fun _ ht => hc.bound _ (ht.trans h)⟩

private theorem side {x a b : ℤ} {i : α} (hc : Carleson T J C)
    (hi : i ∈ T) (hJ : J i ⊆ Icc a b) (hx : x ∉ J i)
    (hl : ¬ J i ⊆ Icc a (x-1)) : J i ⊆ Icc (x+1) b := by
  obtain ⟨v, hv, hn⟩ := Finset.not_subset.mp hl
  intro u hu
  have hv' := mem_Icc.mp (hJ hv)
  have hu' := mem_Icc.mp (hJ hu)
  rw [mem_Icc] at hn ⊢
  have he : x ∉ Icc u v := fun h => hx (hc.convex i hi u hu v hv h)
  rw [mem_Icc] at he
  omega

private theorem split_sum (g : ℤ → ℝ) {x a b : ℤ} (hx : x ∈ Icc a b) :
    (∑ z ∈ Icc a (x-1), (g z - g x)) + (∑ z ∈ Icc (x+1) b, (g z - g x)) =
      (∑ z ∈ Icc a b, g z) - (Icc a b).card * g x := by
  rw [mem_Icc] at hx
  have hd : Disjoint (Icc a (x-1)) (Icc (x+1) b) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    rw [mem_Icc] at hz hz'
    omega
  have he : Icc a (x-1) ∪ Icc (x+1) b = (Icc a b).erase x := by
    ext z
    simp only [mem_union, mem_erase, mem_Icc]
    omega
  have h := sum_erase_add (Icc a b) (fun z => g z - g x) (mem_Icc.mpr hx)
  simp only [sub_self, add_zero] at h
  rw [← sum_union hd, he, h, sum_sub_distrib, sum_const, nsmul_eq_mul]

/-- The discrete embedding. Each f i can be the infimum of g on J i
or any smaller value. There is no additional loss in the constant. -/
theorem Carleson.embed (hc : Carleson T J C)
    {a b : ℤ} (hJ : ∀ i ∈ T, J i ⊆ Icc a b)
    (g : ℤ → ℝ) (f : α → ℝ) (hg : ∀ z ∈ Icc a b, 0 ≤ g z)
    (hf : ∀ i ∈ T, ∀ z ∈ J i, f i ≤ g z) :
    ∑ i ∈ T, (J i).card * f i ≤ C * ∑ z ∈ Icc a b, g z := by
  generalize hI : Icc a b = I at *
  induction I using Finset.strongInductionOn generalizing a b T g f with
  | _ I ih =>
    subst I
    rcases (Icc a b).eq_empty_or_nonempty with he | hn
    · have h0 (i : α) (hi : i ∈ T) : J i = ∅ :=
        Subset.antisymm (by rw [← he]; exact hJ i hi) (empty_subset _)
      rw [sum_eq_zero (fun i hi => by rw [h0 i hi, card_empty, Nat.cast_zero, zero_mul]),
        he, sum_empty, mul_zero]
    obtain ⟨x, hx, hmin⟩ := exists_min_image (Icc a b) g hn
    have hx' := mem_Icc.mp hx
    let L := Icc a (x-1)
    let R := Icc (x+1) b
    let S := T.filter (fun i => x ∉ J i)
    let A := S.filter (fun i => J i ⊆ L)
    let B := S.filter (fun i => ¬ J i ⊆ L)
    have hL : L ⊂ Icc a b :=
      ⟨Icc_subset_Icc le_rfl (by omega), fun h => by
        have := mem_Icc.mp (h hx)
        omega⟩
    have hR : R ⊂ Icc a b :=
      ⟨Icc_subset_Icc (by omega) le_rfl, fun h => by
        have := mem_Icc.mp (h hx)
        omega⟩
    have hs : S ⊆ T := filter_subset _ _
    have ha : A ⊆ T := (filter_subset _ S).trans hs
    have hb : B ⊆ T := (filter_subset _ S).trans hs
    have ha' (i : α) (hi : i ∈ A) : J i ⊆ L := (mem_filter.mp hi).2
    have hb' (i : α) (hi : i ∈ B) : J i ⊆ R := by
      obtain ⟨hi', hl⟩ := mem_filter.mp hi
      obtain ⟨hi'', hx''⟩ := mem_filter.mp hi'
      exact side hc hi'' (hJ i hi'') hx'' hl
    let g' := fun z => g z - g x
    let f' := fun i => f i - g x
    have hp (z : ℤ) (hz : z ∈ Icc a b) : 0 ≤ g' z := sub_nonneg.mpr (hmin z hz)
    have hq (i : α) (hi : i ∈ T) (z : ℤ) (hz : z ∈ J i) : f' i ≤ g' z :=
      sub_le_sub (hf i hi z hz) le_rfl
    have left : ∑ i ∈ A, (J i).card * f' i ≤ C * ∑ z ∈ L, g' z := by
      apply ih L hL (hc.restrict ha) g' f' (a := a) (b := x-1)
      all_goals first | exact ha' | exact fun z hz => hp z (hL.1 hz)
                      | exact fun i hi => hq i (ha hi) | rfl
    have right : ∑ i ∈ B, (J i).card * f' i ≤ C * ∑ z ∈ R, g' z := by
      apply ih R hR (hc.restrict hb) g' f' (a := x+1) (b := b)
      all_goals first | exact hb' | exact fun z hz => hp z (hR.1 hz)
                      | exact fun i hi => hq i (hb hi) | rfl
    have hsub : (∑ i ∈ T, (J i).card * f' i) ≤
        C * ((∑ z ∈ Icc a b, g z) - (Icc a b).card * g x) := by
      have hsum := add_le_add left right
      rw [← mul_add, split_sum g hx] at hsum
      have hu : ∑ i ∈ S, (J i).card * f' i ≤
          C * ((∑ z ∈ Icc a b, g z) - (Icc a b).card * g x) := by
        simpa only [A, B, sum_filter_add_sum_filter_not] using hsum
      apply le_trans _ hu
      rw [← sum_filter_add_sum_filter_not T (fun i => x ∉ J i)]
      apply add_le_of_nonpos_right
      apply sum_nonpos
      intro i hi
      obtain ⟨ht, hx''⟩ := mem_filter.mp hi
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (sub_nonpos.mpr (hf i ht x (by simpa using hx'')))
    have hm := mul_le_mul_of_nonneg_right (hc.bound T (by exact fun _ hi => hi) a b hJ) (hg x hx)
    simp only [f', mul_sub, sum_sub_distrib, ← sum_mul] at hsub
    linarith only [hm, hsub]

#print axioms Carleson.embed
end PilotRegular
