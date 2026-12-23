import LevelProductExceptions
import WeightedDeletionRestrict

/-!
# Blocks of consecutive ordinary levels

Divide the levels from 0 through |P| into consecutive blocks of k
levels, allowing a short last block. Removing every block meeting
a forbidden set Z loses at most |Z| k D ideals. The separated set of
remaining blocks, its cardinality bound and the coverage alternative
will be used to construct the runs.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct WeightedDeletion
open scoped Classical

variable (P : Type) [Fintype P]

/-- Truncation makes the cell defined even for an unused block index. -/
def bucket (k q : ℕ) : Cell P :=
  ⟨min (q * k) (Fintype.card P), min (q * k + (k - 1)) (Fintype.card P),
    min_le_min (Nat.le_add_right _ _) le_rfl, min_le_right _ _⟩

def blocks (k : ℕ) : Finset (Cell P) :=
  (range (Fintype.card P / k + 1)).image (bucket P k)

def live (k : ℕ) (Z : Finset ℕ) :=
  (blocks P k).filter fun c => Disjoint c.levels Z

def lost (k : ℕ) (Z : Finset ℕ) :=
  ((blocks P k).filter fun c => ¬ Disjoint c.levels Z).biUnion Cell.levels

variable {P} {k q t : ℕ} {c : Cell P} {Z : Finset ℕ}

theorem mem_blocks :
    c ∈ blocks P k ↔ ∃ q ≤ Fintype.card P / k, bucket P k q = c := by
  simp only [blocks, mem_image, mem_range, Nat.lt_succ_iff]

theorem mem_live : c ∈ live P k Z ↔ c ∈ blocks P k ∧ Disjoint c.levels Z := mem_filter

theorem bucket_at (hk : 0 < k) (hq : q ≤ Fintype.card P / k) :
    (bucket P k q).At t ↔ t ≤ Fintype.card P ∧ t / k = q := by
  have h := (Nat.le_div_iff_mul_le hk).mp hq
  have hl : q ≤ t / k ↔ q * k ≤ t := Nat.le_div_iff_mul_le hk
  have hr : t / k < q + 1 ↔ t < q * k + k := by
    rw [Nat.div_lt_iff_lt_mul hk, Nat.add_mul, one_mul]
  simp only [bucket, Cell.At]
  omega

theorem bucket_card (hk : 0 < k) (q : ℕ) (P : Type) [Fintype P] :
    (bucket P k q).levels.card ≤ k := by
  simp only [Cell.levels, bucket, Nat.card_Icc]
  omega

theorem bucket_eq (hk : 0 < k) (hc : c ∈ blocks P k) (ht : c.At t) :
    bucket P k (t / k) = c := by
  obtain ⟨q, hq, rfl⟩ := mem_blocks.mp hc
  rw [((bucket_at hk hq).mp ht).2]

theorem blocks_cover (hk : 0 < k) (ht : t ≤ Fintype.card P) :
    ∃ c ∈ blocks P k, c.At t := by
  have hq : t / k ≤ Fintype.card P / k := Nat.div_le_div_right ht
  exact ⟨bucket P k (t/k), mem_blocks.mpr ⟨_, hq, rfl⟩, (bucket_at hk hq).mpr ⟨ht, rfl⟩⟩

theorem live_card (P : Type) [Fintype P] (k : ℕ) (Z : Finset ℕ) :
    (live P k Z).card ≤ Fintype.card P / k + 1 :=
  (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)

theorem live_span (hk : 0 < k) (hc : c ∈ live P k Z) : c.span + 1 ≤ k := by
  have h : c.levels.card ≤ k := by
    obtain ⟨q, _, e⟩ := mem_blocks.mp (mem_live.mp hc).1
    rw [← e]
    exact bucket_card hk q P
  rw [Cell.levels, Nat.card_Icc] at h
  have := c.ordered
  unfold Cell.span
  omega

theorem live_separated (P : Type) [Fintype P] (hk : 0 < k) (Z : Finset ℕ) :
    Separated (live P k Z) id := by
  intro c hc d hd hne
  by_contra hn
  simp only [id, not_or] at hn
  have hc' := c.ordered
  have hd' := d.ordered
  let t := max c.lo d.lo
  have h₁ : c.At t := by simp only [t, Cell.At]; omega
  have h₂ : d.At t := by simp only [t, Cell.At]; omega
  exact hne ((bucket_eq hk (mem_live.mp hc).1 h₁).symm.trans (bucket_eq hk (mem_live.mp hd).1 h₂))

theorem lost_or_live (hk : 0 < k) (Z : Finset ℕ) (ht : t ≤ Fintype.card P) :
    t ∈ lost P k Z ∨ ∃ c ∈ live P k Z, c.At t := by
  obtain ⟨c, hc, ht'⟩ := blocks_cover hk ht
  by_cases h : Disjoint c.levels Z
  · exact .inr ⟨c, mem_live.mpr ⟨hc, h⟩, ht'⟩
  · exact .inl (mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨hc, h⟩, Cell.mem_levels.mpr ht'⟩)

theorem lost_card (P : Type) [Fintype P] (hk : 0 < k) (Z : Finset ℕ) :
    (lost P k Z).card ≤ Z.card * k := by
  let F := fun z => (bucket P k (z / k)).levels
  have h : lost P k Z ⊆ Z.biUnion F := by
    intro t ht
    obtain ⟨c, hc, htc⟩ := mem_biUnion.mp ht
    obtain ⟨hc', hnd⟩ := mem_filter.mp hc
    obtain ⟨z, hzc, hz⟩ := not_disjoint_iff.mp hnd
    refine mem_biUnion.mpr ⟨z, hz, ?_⟩
    unfold F
    rwa [bucket_eq hk hc' (Cell.mem_levels.mp hzc)]
  exact (card_le_card h).trans (union_bound Z F k (fun z _ => bucket_card hk (z / k) P))

variable [PartialOrder P]

def discarded (P : Type) [PartialOrder P] [Fintype P] (k : ℕ) (Z : Finset ℕ) :=
  (lost P k Z).biUnion (level P)

theorem discarded_card (P : Type) [PartialOrder P] [Fintype P] (hk : 0 < k)
    (Z : Finset ℕ) : (discarded P k Z).card ≤ Z.card * k * D P := by
  have h (t : ℕ) (ht : t ∈ lost P k Z) : (level P t).card ≤ D P := by
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp ht
    have ht' := (Cell.mem_levels.mp hc).bound
    exact (level_card_le ht').trans (active_le_D ht')
  exact (union_bound _ _ _ h).trans (Nat.mul_le_mul_right _ (lost_card P hk Z))

theorem discard_or_live (hk : 0 < k) (Z : Finset ℕ) {I : Finset P} (hi : I ∈ ideals P) :
    I ∈ discarded P k Z ∨ ∃ c ∈ live P k Z, c.At I.card := by
  rcases lost_or_live hk Z I.card_le_univ with h | h
  · exact .inl (mem_biUnion.mpr ⟨I.card, h, mem_level.mpr ⟨hi, rfl⟩⟩)
  · exact .inr h

#print axioms live_card
#print axioms live_span
#print axioms live_separated
#print axioms discarded_card
#print axioms discard_or_live
end SparsePenalty
