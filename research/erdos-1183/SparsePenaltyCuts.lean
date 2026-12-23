import SparsePenaltyBase
import WeightedDeletionRestrict
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cut packing for ideal edges

A cut separates two adjacent positions of a carrier. At most B² distinct
atoms have an ideal edge crossing any one cut if the ideal lattice has
width at most B. The bound applies to any monotone location map, so in
particular to the indices of shifted weighted ranks. We sum the maximum
possible cost of each atom over the cut range of an arbitrary chain.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedDeletion
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

/-- Locations respect inclusion, though ties are permitted. -/
def Ordered (f : Finset P → ℕ) : Prop := ∀ ⦃I K⦄, I ⊆ K → f I ≤ f K

def rim (f : Finset P → ℕ) (k : ℕ) : Finset (Finset P) :=
  (ideals P).filter fun I => f I ≤ k ∧
    ∀ K ∈ ideals P, I ⊆ K → f K ≤ k → K ⊆ I

/-- The atoms which are available at the next step above I. -/
def available (I : Finset P) : Finset P :=
  univ.filter fun x => x ∉ I ∧ insert x I ∈ ideals P

def Crossing (f : Finset P → ℕ) (k : ℕ) (x : P) : Prop :=
  ∃ I ∈ ideals P, x ∈ available I ∧ f I ≤ k ∧ k < f (insert x I)

theorem mem_rim {f : Finset P → ℕ} {k : ℕ} {I : Finset P} :
    I ∈ rim f k ↔ I ∈ ideals P ∧ f I ≤ k ∧
      ∀ K ∈ ideals P, I ⊆ K → f K ≤ k → K ⊆ I := mem_filter

theorem mem_available {I : Finset P} {x : P} :
    x ∈ available I ↔ x ∉ I ∧ insert x I ∈ ideals P := by
  simp only [available, mem_filter, mem_univ, true_and]

theorem rim_bound (f : Finset P → ℕ) (k : ℕ) :
    (rim f k).card ≤ width (ideals P) := by
  apply le_width (filter_subset _ _)
  intro I hi J hj hij
  exact Subset.antisymm hij ((mem_rim.mp hi).2.2 J (mem_rim.mp hj).1 hij (mem_rim.mp hj).2.1)

/-- Each available atom gives a distinct ideal of cardinality |I|+1. -/
theorem available_bound (I : Finset P) :
    (available I).card ≤ width (ideals P) := by
  let e := fun x : P => insert x I
  have hj : Set.InjOn e (available I : Set P) := by
    intro x hx y _ he
    have h : x ∈ e y := by rw [← he]; exact mem_insert_self _ _
    exact (mem_insert.mp h).resolve_right (mem_available.mp hx).1
  rw [← card_image_of_injOn hj]
  apply le_width
  · intro J hJ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hJ
    exact (mem_available.mp hx).2
  · apply card_anti (t := I.card + 1)
    intro J hJ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hJ
    exact card_insert_of_notMem (mem_available.mp hx).1

theorem crossing_rim {f : Finset P → ℕ} {k : ℕ} {x : P}
    (hf : Ordered f) (hx : Crossing f k x) :
    ∃ K ∈ rim f k, x ∈ available K := by
  obtain ⟨I, hi, hx, hle, hlt⟩ := hx
  let D := (ideals P).filter fun K => I ⊆ K ∧ f K ≤ k
  have hI : I ∈ D := mem_filter.mpr ⟨hi, Subset.rfl, hle⟩
  obtain ⟨K, hk, hm⟩ := D.exists_maximal ⟨I, hI⟩
  obtain ⟨hK, hik, hfk⟩ := mem_filter.mp hk
  have hK' : K ∈ rim f k := mem_rim.mpr ⟨hK, hfk, fun T ht hkt hft =>
    hm (mem_filter.mpr ⟨ht, hik.trans hkt, hft⟩) hkt⟩
  have hn : x ∉ K := fun h => hlt.not_ge ((hf (insert_subset h hik)).trans hfk)
  refine ⟨K, hK', mem_available.mpr ⟨hn, mem_ideals.mpr ?_⟩⟩
  intro y z hz hyz
  rcases mem_insert.mp hz with hzx | hz
  · subst z
    exact insert_subset (mem_insert_self _ _) (hik.trans (subset_insert x K))
      (mem_ideals.mp (mem_available.mp hx).2 (mem_insert_self _ _) hyz)
  · exact mem_insert_of_mem (mem_ideals.mp hK hz hyz)

theorem crossing_bound {f : Finset P → ℕ} (hf : Ordered f) (k : ℕ)
    {B : ℕ} (hB : width (ideals P) ≤ B) :
    (univ.filter (Crossing f k)).card ≤ B ^ 2 := by
  have h : univ.filter (Crossing f k) ⊆ (rim f k).biUnion available := by
    intro x hx
    exact mem_biUnion.mpr (crossing_rim hf (mem_filter.mp hx).2)
  refine (card_le_card h).trans ?_
  rw [sq]
  exact (union_bound _ _ B (fun I _ => (available_bound I).trans hB)).trans
    (Nat.mul_le_mul_right _ ((rim_bound f k).trans hB))

/-- One edge is charged just for its intersection with the selected cuts. -/
def edgeCuts (f : Finset P → ℕ) (l r : ℕ) (I : Finset P) (x : P) : ℕ :=
  ((Ico l r).filter (fun k => f I ≤ k ∧ k < f (insert x I))).card

/-- The largest single edge cost of x, in the range [l,r). -/
def charge (f : Finset P → ℕ) (l r : ℕ) (x : P) : ℕ :=
  ((ideals P).filter fun I => x ∈ available I).sup fun I => edgeCuts f l r I x

theorem charge_bound (f : Finset P → ℕ) (l r : ℕ) (x : P) :
    charge f l r x ≤ ((Ico l r).filter fun k => Crossing f k x).card := by
  refine Finset.sup_le_iff.mpr ?_
  intro I hI
  refine card_le_card ?_
  intro k hk
  exact mem_filter.mpr ⟨(mem_filter.mp hk).1, I, (mem_filter.mp hI).1, (mem_filter.mp hI).2,
    (mem_filter.mp hk).2⟩

/-- The cut packing estimate of Section 5 (formula sparse:cuts). -/
theorem cut_packing {f : Finset P → ℕ} (hf : Ordered f) (l r : ℕ)
    {B : ℕ} (hB : width (ideals P) ≤ B) :
    ∑ x, charge f l r x ≤ B ^ 2 * (r - l) := by
  calc
    ∑ x, charge f l r x ≤ ∑ x : P, ((Ico l r).filter fun k => Crossing f k x).card :=
      sum_le_sum fun x _ => charge_bound f l r x
    _ = ∑ k ∈ Ico l r, (univ.filter (Crossing f k)).card := by
      simp_rw [Finset.card_filter]
      exact sum_comm
    _ ≤ ∑ _k ∈ Ico l r, B ^ 2 :=
      sum_le_sum fun k _ => crossing_bound hf k hB
    _ = B ^ 2 * (r - l) := by simp [Nat.card_Ico, Nat.mul_comm]

theorem carrier_packing (A : Finset ℤ) (s : ℤ) (a : P → ℕ)
    {C : Finset (Finset P)} {L R : Finset P} (hl : L ∈ C) (hr : R ∈ C)
    {B : ℕ} (hB : width (ideals P) ≤ B) :
    ∑ x, charge (loc A s a) (loc A s a L) (loc A s a R) x ≤
      B ^ 2 * cuts (loc A s a) C :=
  (cut_packing (fun _ _ h => loc_mono A s a h) _ _ hB).trans
    (Nat.mul_le_mul_left _ (le_cuts hl hr))

#print axioms available_bound
#print axioms crossing_bound
#print axioms cut_packing
#print axioms carrier_packing
end SparsePenalty
