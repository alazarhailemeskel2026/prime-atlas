import SumsetModerateIsolation

/-!
# Contacts between translated intervals

A translate meets at most two translates from an n-separated family.
For a selected family S inside W this gives two useful conclusions.
At least |S|-2(|W|-|S|) of the selected shifts are isolated. Given
K ≤ |S|, one can also isolate K selected translates by discarding
at most 2K|W|/|S| unselected shifts, in the division-free form below.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
namespace SumsetModerate

variable {W S T : Finset ℤ} {k d n : ℕ} {a : ℤ}

def contacts (T : Finset ℤ) (n : ℕ) (x : ℤ) :=
  T.filter (fun y => x < y+n ∧ y < x+n)

theorem contact_count (hs : Separated S n) (x : ℤ) : (contacts S n x).card ≤ 2 := by
  let L := (contacts S n x).filter (· ≤ x)
  let R := (contacts S n x).filter (x < ·)
  have hl : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    obtain ⟨hz, hz'⟩ := mem_filter.mp hz
    obtain ⟨hy, hy₁, _⟩ := mem_filter.mp hy
    obtain ⟨hz, hz₁, _⟩ := mem_filter.mp hz
    have hh := hs y hy z hz
    have hh' := hs z hz y hy
    omega
  have hr : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    obtain ⟨hz, hz'⟩ := mem_filter.mp hz
    obtain ⟨hy, _, hy₁⟩ := mem_filter.mp hy
    obtain ⟨hz, _, hz₁⟩ := mem_filter.mp hz
    have hh := hs y hy z hz
    have hh' := hs z hz y hy
    omega
  have hu : contacts S n x ⊆ L ∪ R := by
    intro y hy
    exact mem_union.mpr ((le_or_gt y x).imp (fun h => mem_filter.mpr ⟨hy,h⟩)
      (fun h => mem_filter.mpr ⟨hy,h⟩))
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add hl hr))

theorem contacts_sum (hs : Separated S n) (T : Finset ℤ) :
    ∑ x ∈ S, (contacts T n x).card ≤ T.card * 2 := by
  have he : ∑ x ∈ S, (contacts T n x).card = ∑ y ∈ T, (contacts S n y).card := by
    simp only [contacts, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [and_comm]
  rw [he]
  have hh := sum_le_sum (s := T) (fun y _ => contact_count hs y)
  simpa only [sum_const, smul_eq_mul] using hh

private theorem cheap_subset (f : ℤ → ℕ) (hk : k ≤ S.card) :
    ∃ R ⊆ S, R.card = k ∧ S.card * ∑ x ∈ R, f x ≤ k * ∑ x ∈ S, f x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le hk with he | hl
    · exact ⟨S, Subset.rfl, he.symm, by rw [he]⟩
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image f (card_pos.mp (by omega))
    have he := card_erase_add_one hx
    obtain ⟨R, hr, hcard, hb⟩ := ih _ (erase_ssubset hx) (by omega)
    have ht := hr.trans (erase_subset x S)
    have hsum : ∑ i ∈ R, f i ≤ k*f x := by
      have hh := sum_le_sum (s := R) (fun i hi => hmax i (ht hi))
      simpa only [sum_const, smul_eq_mul, hcard] using hh
    refine ⟨R, ht, hcard, ?_⟩
    rw [← he, ← sum_erase_add S f hx, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    exact Nat.add_le_add hb hsum

theorem separated_isolated (h : S ⊆ W) (hs : Separated S n) :
    ∃ R, Isolated R W n ∧ 3*S.card ≤ R.card+2*W.card := by
  let B := (W \ S).biUnion (contacts S n)
  refine ⟨S \ B, ⟨sdiff_subset.trans h, ?_⟩, ?_⟩
  · intro x hx y hy hne
    obtain ⟨hx, hxb⟩ := mem_sdiff.mp hx
    by_cases hys : y ∈ S
    · exact (lt_or_gt_of_ne hne).imp (hs _ hx _ hys) (hs _ hys _ hx)
    by_contra! hnot
    exact hxb (mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨hy, hys⟩,
      mem_filter.mpr ⟨hx,hnot.1,hnot.2⟩⟩)
  · have hb : B.card ≤ (W \ S).card * 2 :=
      card_biUnion_le_card_mul _ _ _ (fun y _ => contact_count hs y)
    rw [card_sdiff_of_subset h] at hb
    have hc := card_sdiff_add_card_inter S B
    have hi := card_le_card (inter_subset_right : S ∩ B ⊆ B)
    have := card_le_card h
    omega

theorem isolate_by_deleting (h : S ⊆ W) (hs : Separated S n) (hk : k ≤ S.card) :
    ∃ V ⊆ W, ∃ R, Isolated R V n ∧ R.card = k ∧
      S.card * (W \ V).card ≤ 2*k*W.card := by
  obtain ⟨R, hr, hcard, hcost⟩ := cheap_subset (fun x => (contacts (W \ S) n x).card) hk
  let B := R.biUnion (contacts (W \ S) n)
  have hb : B ⊆ W \ S := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hsub : S ⊆ W \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨h hx, fun h' => (mem_sdiff.mp (hb h')).2 hx⟩
  refine ⟨W \ B, sdiff_subset, R, ⟨hr.trans hsub, ?_⟩, hcard, ?_⟩
  · intro x hx y hy hne
    obtain ⟨hy, hyb⟩ := mem_sdiff.mp hy
    by_cases hys : y ∈ S
    · exact (lt_or_gt_of_ne hne).imp (hs _ (hr hx) _ hys) (hs _ hys _ (hr hx))
    by_contra! hnot
    exact hyb (mem_biUnion.mpr ⟨x, hx,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hys⟩, hnot.2, hnot.1⟩⟩)
  · have hs' : W \ (W \ B) ⊆ B := by
      intro x hx
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => hn (mem_sdiff.mpr ⟨hx,h'⟩)
    have h₁ := (card_le_card hs').trans card_biUnion_le
    have h₂ := (contacts_sum hs (W \ S)).trans
      (Nat.mul_le_mul_right 2 (card_le_card sdiff_subset))
    exact (Nat.mul_le_mul_left S.card h₁).trans
      (hcost.trans ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring)))

/-- A run is separated at every window length at most its step. -/
theorem run_separated (ht : Run W k a d) (hn : n ≤ d) :
    ∃ S ⊆ W, S.card = k ∧ Separated S n := by
  let f (i : ℕ) := a + (i : ℤ)*d
  have hd : 0 < (d : ℤ) := by exact_mod_cast ht.1
  have hi : Function.Injective f := by
    intro i j h
    exact_mod_cast mul_right_cancel₀ hd.ne' (add_left_cancel h)
  refine ⟨(range k).image f, ?_, (card_image_of_injective _ hi).trans (card_range k), ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ht.2 _ (mem_range.mp hi)
  · intro x hx y hy hlt
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    unfold f at *
    have hlt' := (mul_lt_mul_iff_left₀ hd).mp (lt_of_add_lt_add_left hlt)
    have hh := mul_le_mul_of_nonneg_right (show (i : ℤ)+1 ≤ j by omega) hd.le
    rw [add_mul, one_mul] at hh
    omega

theorem run_isolated (ht : Run W k a d) (hn : n ≤ d) :
    ∃ R, Isolated R W n ∧ 3*k ≤ R.card+2*W.card := by
  obtain ⟨S, hs, hc, hsep⟩ := run_separated ht hn
  simpa only [hc] using separated_isolated hs hsep

#print axioms contact_count
#print axioms run_isolated
#print axioms isolate_by_deleting
end SumsetModerate
