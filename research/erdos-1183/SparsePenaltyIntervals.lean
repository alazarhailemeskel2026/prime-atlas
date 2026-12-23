import SparsePenaltyCuts
import WeightedLevelInterval

/-!
# A copy of an ideal interval inside a carrier

For endpoints L ⊆ R contained in the cut range, the distance between
their locations is bounded by the sum of the edge charges on R ∖ L.
Restricting an integer carrier to the interval between any two ranks
only subtracts a constant from locations inside. This gives the size of
the smallest carrier interval for the translated copy on R ∖ L.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P] {L R Q : Finset P}
variable {f : Finset P → ℕ} {l r : ℕ}

/-- The full length of an edge inside the cut range is charged to its atom. -/
theorem edge_le_charge {x : P} (hL : L ∈ ideals P) (hx : x ∈ available L)
    (hl : l ≤ f L) (hr : f (insert x L) ≤ r) :
    f (insert x L) - f L ≤ charge f l r x := by
  refine le_trans (b := edgeCuts f l r L x) ?_
    (le_sup (f := fun K => edgeCuts f l r K x) (mem_filter.mpr ⟨hL, hx⟩))
  rw [← Nat.card_Ico]
  refine card_le_card ?_
  intro k hk
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hk
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl.trans h₁, h₂.trans_le hr⟩, h₁, h₂⟩

/-- Follow a chain from L to R by adding a minimal remaining atom at
    each step. The gap may also be empty. -/
theorem gap_charge (hf : Ordered f) (hL : L ∈ ideals P) (hR : R ∈ ideals P)
    (hlr : L ⊆ R) (hg : IsGap L R Q) (hl : l ≤ f L) (hr : f R ≤ r) :
    f R - f L ≤ ∑ x ∈ Q, charge f l r x := by
  induction Q using Finset.strongInductionOn generalizing L with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with he | hn
    · have h : R ⊆ L := by
        intro x hx
        by_contra ht
        exact notMem_empty x (he ▸ (hg x).mpr ⟨hx, ht⟩)
      rw [Subset.antisymm h hlr, Nat.sub_self]
      exact Nat.zero_le _
    obtain ⟨x, hx, hm⟩ := Q.exists_minimal hn
    obtain ⟨hxr, hxl⟩ := (hg x).mp hx
    have hn' : insert x L ∈ ideals P := by
      apply mem_ideals.mpr
      intro y z hz hyz
      rcases mem_insert.mp hz with hzx | hz
      · subst z
        by_cases hy : y ∈ L
        · exact mem_insert_of_mem hy
        · have hq := (hg y).mpr ⟨mem_ideals.mp hR hxr hyz, hy⟩
          exact mem_insert.mpr (.inl (le_antisymm hyz (hm hq hyz)))
      · exact mem_insert_of_mem (mem_ideals.mp hL hz hyz)
    have hsub : insert x L ⊆ R := insert_subset hxr hlr
    have hg' : IsGap (insert x L) R (Q.erase x) := by
      intro y
      rw [mem_erase, hg y, mem_insert, not_or]
      exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₂, h₁, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩
    have h₁ := edge_le_charge hL (mem_available.mpr ⟨hxl, hn'⟩) hl ((hf hsub).trans hr)
    have h₂ := ih _ (erase_ssubset hx) hn' hsub hg' (hl.trans (hf (subset_insert x L)))
    rw [← sum_erase_add _ _ hx]
    omega

/-- Consecutive members of A between y and z inclusive. -/
def window (A : Finset ℤ) (y z : ℤ) : Finset ℤ :=
  A.filter (fun w => y ≤ w ∧ w ≤ z)

variable {A : Finset ℤ} {y z w : ℤ}

theorem mem_window : w ∈ window A y z ↔ w ∈ A ∧ y ≤ w ∧ w ≤ z := mem_filter

theorem index_window (A : Finset ℤ) (hy : y ≤ w) (hz : w ≤ z + 1) :
    index A y + index (window A y z) w = index A w := by
  let U := A.filter (· < y)
  let V := (window A y z).filter (· < w)
  have hd : Disjoint U V := by
    refine disjoint_left.mpr ?_
    intro x hx h
    exact (mem_filter.mp hx).2.not_ge (mem_window.mp (mem_filter.mp h).1).2.1
  have hu : U ∪ V = A.filter (· < w) := by
    ext x
    simp only [U, V, mem_union, mem_filter, mem_window]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨⟨h₁, _⟩, h₂⟩)
      · exact ⟨h₁, h₂.trans_le hy⟩
      · exact ⟨h₁, h₂⟩
    · rintro ⟨ha, hb⟩
      rcases lt_or_ge x y with h | h
      · exact .inl ⟨ha, h⟩
      · exact .inr ⟨⟨ha, h, by omega⟩, hb⟩
  exact (card_union_of_disjoint hd).symm.trans (congrArg Finset.card hu)

theorem index_succ (hz : z ∈ A) : index A (z + 1) = index A z + 1 := by
  have he : A.filter (· < z + 1) = insert z (A.filter (· < z)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨ha, hb⟩
      rcases eq_or_ne x z with h | h
      · exact .inl h
      · exact .inr ⟨ha, by omega⟩
    · rintro (rfl | ⟨ha, hb⟩)
      · exact ⟨hz, by omega⟩
      · exact ⟨ha, by omega⟩
  unfold index
  rw [he, card_insert_of_notMem (by simp)]

theorem window_card (h : y ≤ z) (hz : z ∈ A) :
    (window A y z).card = index A z - index A y + 1 := by
  have e := index_window A (y := y) (z := z) (w := z+1) (by omega) le_rfl
  have he : index (window A y z) (z + 1) = (window A y z).card := by
    unfold index
    rw [filter_true_of_mem]
    intro x hx
    have := (mem_window.mp hx).2.2
    omega
  rw [he, index_succ hz] at e
  have := index_mono A h
  omega

variable {s : ℤ} {a : P → ℕ}

/-- The actual carrier interval of the copy, with its original spacings. -/
def carrier (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (L R : Finset P) :=
  window A (rank s a L) (rank s a R)

omit [PartialOrder P] [Fintype P] in
theorem rank_mono (s : ℤ) (a : P → ℕ) (h : L ⊆ R) : rank s a L ≤ rank s a R := by
  have := mass_mono a h
  unfold rank
  omega

theorem carrier_card (ha : Fits A s a) (hR : R ∈ ideals P) (hlr : L ⊆ R) :
    (carrier A s a L R).card = loc A s a R - loc A s a L + 1 :=
  window_card (rank_mono s a hlr) (ha R hR)

theorem carrier_interval (ha : Fits A s a) {I : Finset P} (hi : I ∈ interval L R) :
    rank s a I ∈ carrier A s a L R := by
  obtain ⟨hI, h₁, h₂⟩ := mem_interval.mp hi
  exact mem_window.mpr ⟨ha _ hI, rank_mono s a h₁, rank_mono s a h₂⟩

theorem carrier_fits (ha : Fits A s a) (hL : L ∈ ideals P) (hR : R ∈ ideals P)
    (hlr : L ⊆ R) (hg : IsGap L R Q) :
    Fits (carrier A s a L R) (rank s a L) (fun x : Q => a x.val) := by
  intro I hi
  rw [← paste_rank hg I a s]
  exact carrier_interval ha (paste_mem_interval hL hR hlr hg hi)

theorem carrier_charge (ha : Fits A s a) (hL : L ∈ ideals P) (hR : R ∈ ideals P)
    (hlr : L ⊆ R) (hg : IsGap L R Q) (hl : l ≤ loc A s a L) (hr : loc A s a R ≤ r) :
    (carrier A s a L R).card ≤ 1 + ∑ x ∈ Q, charge (loc A s a) l r x := by
  rw [carrier_card ha hR hlr, Nat.add_comm]
  exact Nat.add_le_add_left (gap_charge (fun _ _ h => loc_mono A s a h) hL hR hlr hg hl hr) _

#print axioms gap_charge
#print axioms index_window
#print axioms window_card
#print axioms carrier_fits
#print axioms carrier_charge
end SparsePenalty
