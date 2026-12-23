import LevelProductCell
import Mathlib.Tactic.Ring

/-!
# Mass and overlap for collections of ordinary-level cells

No disjointness between partitions is assumed. Each level is allowed
in at most b+1 cells, counted with multiplicity. Each persistent set
is allowed b exceptional atoms. These are the two inputs in the
combinatorial part of the packing lemma. We count all occurrences of
each moving atom using its first and last switches.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open WeightedPoset WeightedLevel LevelProduct

namespace Cells

variable {P : Type} [Fintype P] [PartialOrder P]
  {a : P → ℕ} {S D : Finset ℕ} {f : ℕ → Cell P} {b r i : ℕ}
  {L H : Finset P} {x : P}

/-- Center before applying the common translation. -/
def center (a : P → ℕ) (c : Cell P) : ℕ := mass a (A P c.lo)

/-- Full length of the moving factor. -/
def len (a : P → ℕ) (c : Cell P) : ℕ := mass a c.Q + 1

def small (a : P → ℕ) (c : Cell P) (r : ℕ) : Finset P :=
  c.H.filter fun x => a x ≤ r

/-- The exceptional atoms may depend on the cell. -/
structure Data (a : P → ℕ) (S : Finset ℕ) (f : ℕ → Cell P) (b : ℕ) : Prop where
  moves : ∀ i ∈ S, 2 ≤ len a (f i)
  overlap : ∀ t, (S.filter fun i => (f i).At t).card ≤ b + 1
  aside : ∀ i ∈ S, ∃ E : Finset P, E.card ≤ b ∧ mass a ((f i).H \ E) ≤ len a (f i)

theorem Data.restrict (h : Data a S f b) (hs : D ⊆ S) : Data a D f b :=
  ⟨fun _ hi => h.moves _ (hs hi),
    fun t => (card_le_card (filter_subset_filter _ hs)).trans (h.overlap t),
    fun _ hi => h.aside _ (hs hi)⟩

omit [Fintype P] [PartialOrder P] in
theorem one_mass (a : P → ℕ) (hx : x ∈ H) : a x ≤ mass a H :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hx

omit [Fintype P] [PartialOrder P] in
theorem union_le (a : P → ℕ) (L H : Finset P) :
    mass a (L ∪ H) ≤ mass a L + mass a H := by
  have hs : mass a (L ∪ H) + mass a (L ∩ H) = mass a L + mass a H := sum_union_inter
  omega

theorem disjoint_base {c : Cell P} (h : H ⊆ c.whole) :
    Disjoint (A P c.lo) H := by
  exact disjoint_left.mpr fun _ ha hx => (mem_V.mp (h hx)).2 ha

theorem base_le {c : Cell P} (a : P → ℕ) (h : L ⊆ c.H) :
    center a c + mass a L + mass a c.Q ≤ mass a univ := by
  have hd : Disjoint L c.Q := disjoint_left.mpr fun _ hx hy => (Cell.mem_Q.mp hy).2 (h hx)
  have hsub : L ∪ c.Q ⊆ c.whole :=
    union_subset (h.trans c.H_whole) (fun _ hx => (Cell.mem_Q.mp hx).1)
  have he : center a c + (mass a L + mass a c.Q) = mass a (A P c.lo ∪ (L ∪ c.Q)) := by
    unfold center mass
    rw [sum_union (disjoint_base hsub), sum_union hd]
  rw [Nat.add_assoc, he]
  exact mass_mono a (subset_univ _)

/-- For any radius dominating the length, at most b persistent atoms are
heavier than the radius. All other persistent atoms have controlled mass. -/
theorem Data.light (h : Data a S f b) (hi : i ∈ S) (hr : len a (f i) ≤ r) :
    ((f i).H ∩ (univ.filter fun x => r < a x)).card ≤ b ∧
    mass a (small a (f i) r) ≤ (b+1)*r := by
  obtain ⟨E, he, hw⟩ := h.aside i hi
  have hb : (f i).H ∩ (univ.filter fun x => r < a x) ⊆ E := by
    intro x hx
    obtain ⟨hx', hgt⟩ := mem_inter.mp hx
    by_contra hn
    exact (not_lt_of_ge ((one_mass a (mem_sdiff.mpr ⟨hx',hn⟩)).trans (hw.trans hr)))
      (mem_filter.mp hgt).2
  refine ⟨(card_le_card hb).trans he, ?_⟩
  let V := small a (f i) r ∩ E
  have hs : small a (f i) r ⊆ ((f i).H \ E) ∪ V := by
    intro x hx
    by_cases hm : x ∈ E
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hx,hm⟩))
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hm⟩))
  have hv : mass a V ≤ b*r := by
    have hsum : mass a V ≤ ∑ _ ∈ V, r :=
      sum_le_sum fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2
    rw [sum_const, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans he))
  apply le_trans (mass_mono a hs)
  apply le_trans (union_le a _ _)
  rw [Nat.succ_mul]
  omega

/-- The same atom can move at its two switches, with up to b+1 cells
at each switch. -/
theorem Data.occurrences (h : Data a S f b) (x : P) :
    (S.filter (fun i => x ∈ (f i).Q)).card ≤ 2*(b+1) := by
  have hs : S.filter (fun i => x ∈ (f i).Q) ⊆
      S.filter (fun i => (f i).At (first x)) ∪ S.filter (fun i => (f i).At (last x+1)) := by
    intro i hi
    obtain ⟨hi, hx⟩ := mem_filter.mp hi
    rcases Cell.Q_switch hx with ht | ht
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi, ht.1.le, ht.2⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi, ht.1.le, ht.2⟩))
  apply le_trans (card_le_card hs)
  apply le_trans (card_union_le _ _)
  rw [two_mul]
  exact Nat.add_le_add (h.overlap _) (h.overlap _)

/-- Charge moving intervals to the mass of their union or any larger set. -/
theorem Data.lengths (h : Data a S f b) (hH : ∀ i ∈ S, (f i).Q ⊆ H) :
    (∑ i ∈ S, len a (f i)) ≤ 4*(b+1)*mass a H := by
  have hs : ∀ i ∈ S, mass a (f i).Q = ∑ x ∈ H, if x ∈ (f i).Q then a x else 0 := by
    intro i hi
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hH i hi)]
    rfl
  have hw : (∑ i ∈ S, mass a (f i).Q) ≤ 2*(b+1)*mass a H := by
    rw [sum_congr rfl hs, sum_comm, mass, mul_sum]
    apply sum_le_sum
    intro x _
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h.occurrences x)
  calc
    _ ≤ ∑ i ∈ S, 2 * mass a (f i).Q := by
      apply sum_le_sum
      intro i hi
      have hm := h.moves i hi
      unfold len at *
      omega
    _ ≤ 2 * (2*(b+1)*mass a H) := by rw [← mul_sum]; exact Nat.mul_le_mul_left 2 hw
    _ = _ := by ring

#print axioms Data.light
#print axioms Data.lengths
end Cells
end PilotRegular
