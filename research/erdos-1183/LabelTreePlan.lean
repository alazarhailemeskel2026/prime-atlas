import StageBudgets
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# A common plan for nested site partitions

At index j the sites are partitioned by equality of P j. Each partition
coarsens the preceding one. For every index j, even when the same
partition occurs more than once, each class is exactly the site list of
a subplan of depth at most j+1. The empty plan is kept as a subplan,
so empty supports require no distinguished site.

No order on the site or label type is assumed. The construction orders
the leaves, which will induce the order used in the signing law.
-/

set_option autoImplicit false
open Finset StageBudgets
open scoped Classical
noncomputable section

namespace LabelTree

variable {V α : Type} {P : ℕ → V → α}

/-- Equality of labels at a finer index implies equality at a coarser one. -/
def Coarsens (P : ℕ → V → α) : Prop :=
  ∀ ⦃j k : ℕ⦄, j ≤ k → ∀ ⦃v w⦄, P j v = P j w → P k v = P k w

/-- The first k layers on a subset S, with local depth control. -/
private structure Layers (P : ℕ → V → α) (k : ℕ) (S : Finset V) (t : Plan V) : Prop where
  leaves : ∀ v, v ∈ t.sites ↔ v ∈ S
  unique : t.sites.Nodup
  height : t.depth ≤ k + 1
  empty : Plan.empty.Inside t
  block : ∀ j < k, ∀ v ∈ S, ∃ b : Plan V, b.Inside t ∧ b.depth ≤ j + 1 ∧
    ∀ w, w ∈ b.sites ↔ w ∈ S ∧ P j w = P j v

private theorem no_sites (P : ℕ → V → α) (k : ℕ) : Layers P k ∅ .empty :=
  ⟨by simp [Plan.sites], by simp [Plan.sites], Nat.zero_le _, .here, by simp⟩

private theorem leaves_only (P : ℕ → V → α) (S : Finset V) :
    ∃ t, Layers P 0 S t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.empty, no_sites P 0⟩
  | @insert x S hx ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨.snoc t (.leaf x), ?_, ?_, ?_, .earlier ht.empty, ?_⟩
    · simp [Plan.sites, ht.leaves, or_comm]
    · refine List.nodup_append.mpr ⟨ht.unique, by simp [Plan.sites], ?_⟩
      intro u hu v hv h
      have hvx : v = x := by simpa [Plan.sites] using hv
      exact hx ((h.trans hvx) ▸ (ht.leaves u).mp hu)
    · exact max_le ht.height (le_refl 1)
    · intro j hj
      exact (Nat.not_lt_zero _ hj).elim

private theorem append_class (hn : Coarsens P) {S : Finset V} {k : ℕ} (x : V)
    {a d : Plan V}
    (ha : Layers P (k+1) (S.filter fun u => P k u ≠ P k x) a)
    (hd : Layers P k (S.filter fun u => P k u = P k x) d) :
    Layers P (k+1) S (.snoc a d) := by
  have h₁ (u) : u ∈ a.sites ↔ u ∈ S ∧ P k u ≠ P k x := (ha.leaves u).trans mem_filter
  have h₂ (u) : u ∈ d.sites ↔ u ∈ S ∧ P k u = P k x := (hd.leaves u).trans mem_filter
  refine ⟨?_, ?_, max_le ha.height (Nat.succ_le_succ hd.height), .earlier ha.empty, ?_⟩
  · intro u
    rw [Plan.sites,List.mem_append,h₁,h₂]
    by_cases h : P k u = P k x <;> simp [h]
  · refine List.nodup_append.mpr ⟨ha.unique, hd.unique, ?_⟩
    rintro u hu v hv rfl
    exact ((h₁ u).mp hu).2 ((h₂ u).mp hv).2
  intro j hj v hv
  have hjk := Nat.le_of_lt_succ hj
  by_cases h : P k v = P k x
  · rcases hjk.eq_or_lt with rfl | hj'
    · refine ⟨d, .child .here, hd.height, ?_⟩
      intro w
      rw [h₂,h]
    obtain ⟨b,hb,he,hw⟩ := hd.block j hj' v (mem_filter.mpr ⟨hv,h⟩)
    refine ⟨b, .child hb, he, ?_⟩
    intro w
    rw [hw,mem_filter]
    exact ⟨fun H => ⟨H.1.1,H.2⟩, fun H => ⟨⟨H.1,(hn hjk H.2).trans h⟩,H.2⟩⟩
  obtain ⟨b,hb,he,hw⟩ := ha.block j hj v (mem_filter.mpr ⟨hv,h⟩)
  refine ⟨b, .earlier hb, he, ?_⟩
  intro w
  rw [hw,mem_filter]
  exact ⟨fun H => ⟨H.1.1,H.2⟩,
    fun H => ⟨⟨H.1,fun e => h ((hn hjk H.2).symm.trans e)⟩,H.2⟩⟩

private theorem layered (hn : Coarsens P) (k : ℕ) (S : Finset V) :
    ∃ t, Layers P k S t := by
  induction k generalizing S with
  | zero => exact leaves_only P S
  | succ k ih =>
    induction S using Finset.strongInductionOn with
    | _ S ihr =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · exact ⟨.empty,no_sites P _⟩
      let A := S.filter fun u => P k u ≠ P k x
      have hA : A ⊂ S := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hx)).2 rfl⟩
      obtain ⟨a,ha⟩ := ihr A hA
      obtain ⟨d,hd⟩ := ih (S.filter fun u => P k u = P k x)
      exact ⟨_,append_class hn x ha hd⟩

/-- A finite site set admits a last level at which any pair first merges.
Pairs which never merge make no demand on this level. -/
private theorem stable [Fintype V] (hn : Coarsens P) :
    ∃ K : ℕ, ∀ j v w, P (min j K) v = P (min j K) w ↔ P j v = P j w := by
  have bound (z : V × V) :
      ∃ k, (∃ j, P j z.1 = P j z.2) → P k z.1 = P k z.2 := by
    by_cases h : ∃ j, P j z.1 = P j z.2
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose k hk using bound
  let K := univ.sup k
  refine ⟨K, fun j v w => ⟨fun h => hn (min_le_left _ _) h, ?_⟩⟩
  intro h
  rcases le_total j K with h' | h'
  · rwa [min_eq_left h']
  rw [min_eq_right h']
  exact hn (le_sup (f := k) (mem_univ (v,w))) (hk (v,w) ⟨j,h⟩)

/-- All the partition blocks, even at indices above the last change. -/
structure Layout (P : ℕ → V → α) (t : Plan V) : Prop where
  leaves : ∀ v, v ∈ t.sites
  unique : t.sites.Nodup
  empty : Plan.empty.Inside t
  block : ∀ j v, ∃ b : Plan V, b.Inside t ∧ b.depth ≤ j + 1 ∧
    ∀ w, w ∈ b.sites ↔ P j w = P j v

theorem layout_exists [Fintype V] (hn : Coarsens P) : ∃ t, Layout P t := by
  obtain ⟨K,hK⟩ := stable hn
  obtain ⟨t,h⟩ := layered hn (K+1) univ
  refine ⟨t, fun v => (h.leaves v).mpr (mem_univ v), h.unique, h.empty, ?_⟩
  intro j v
  obtain ⟨b,hb,hd,hw⟩ := h.block (min j K) (Nat.lt_succ_of_le (min_le_right _ _)) v
    (mem_univ v)
  refine ⟨b,hb,hd.trans (Nat.succ_le_succ (min_le_left _ _)),?_⟩
  intro w
  rw [hw,hK, and_iff_right (mem_univ w)]

#print axioms layout_exists

end LabelTree
