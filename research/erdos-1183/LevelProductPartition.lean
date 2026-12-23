import LevelProductCharge
import LevelProductPath

/-!
# A charged partition into terminal products

A leaf stores its interval and the list of all sets made persistent
along its path. Every level of the parent is assigned to a unique
leaf. The sum of reciprocal fourth-power path costs is at most four,
with a sharper budget of one when the parent is already terminal.
All recursions in the construction take place in proofs by induction
on an upper bound for the span.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

structure Leaf (P : Type) [Fintype P] where
  cell : Cell P
  path : List (Finset P)

variable {P : Type} [Fintype P] [PartialOrder P] {c d : Cell P} {p q : Leaf P}
variable {S : Finset (Leaf P)} {t : ℕ}

def Leaf.cost (p : Leaf P) := charge p.path
def Leaf.h (p : Leaf P) := J p.cell.H
def Leaf.Ψ (p : Leaf P) := psi p.path

structure Partition (c : Cell P) (S : Finset (Leaf P)) : Prop where
  route : ∀ p ∈ S, Route c p.cell p.path
  terminal : ∀ p ∈ S, p.cell.Terminal
  covers : ∀ t, c.At t → ∃ p ∈ S, p.cell.At t
  unique : ∀ p ∈ S, ∀ q ∈ S, ∀ t, p.cell.At t → q.cell.At t → p = q

namespace Partition
variable (h : Partition c S)
include h

theorem inside (hp : p ∈ S) : p.cell.Inside c := (h.route _ hp).inside

theorem exactly_one (ht : c.At t) : ∃! p, p ∈ S ∧ p.cell.At t := by
  obtain ⟨p,hp,ht'⟩ := h.covers _ ht
  exact ⟨p,⟨hp,ht'⟩,fun q hq => h.unique q hq.1 p hp _ hq.2 ht'⟩

theorem separated (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    p.cell.hi < q.cell.lo ∨ q.cell.hi < p.cell.lo := by
  by_cases h₁ : p.cell.hi < q.cell.lo
  · exact .inl h₁
  by_cases h₂ : q.cell.hi < p.cell.lo
  · exact .inr h₂
  rcases le_total p.cell.lo q.cell.lo with hl | hl
  · exact (hne (h.unique p hp q hq _ ⟨hl,le_of_not_gt h₁⟩ q.cell.lo_at)).elim
  · exact (hne (h.unique p hp q hq _ p.cell.lo_at ⟨hl,le_of_not_gt h₂⟩)).elim

theorem product_on (hp : p ∈ S) (ht : p.cell.At t) :
    c.H ⊆ p.cell.H ∧ p.cell.H ⊆ U P t ∧ Parallel p.cell.H p.cell.Q ∧
    Factor (A P p.cell.lo) (B P p.cell.hi) p.cell.H p.cell.Q :=
  ⟨(h.inside hp).persistent,Cell.H_active ht,h.terminal p hp,
    Cell.terminal_product (h.terminal p hp)⟩

end Partition

/-- The charged statement uses the actual newly persistent sets of the chosen paths. -/
structure Charged (c : Cell P) (S : Finset (Leaf P)) : Prop extends Partition c S where
  bound : (∑ p ∈ S, p.cost) ≤ 4

private def push (c d : Cell P) (p : Leaf P) : Leaf P :=
  ⟨p.cell,c.added d :: p.path⟩

private theorem push_injective (c d : Cell P) : Function.Injective (push c d) := by
  rintro ⟨a,X⟩ ⟨b,Y⟩ h
  simp [push] at h
  rw [h.1,h.2]

private def joinChildren (c : Cell P) (T : Cell P → Finset (Leaf P)) : Finset (Leaf P) :=
  c.children.biUnion (fun d => (T d).image (push c d))

private theorem mem_join {T : Cell P → Finset (Leaf P)} :
    p ∈ joinChildren c T ↔ ∃ d ∈ c.children, ∃ q ∈ T d, push c d q = p := by
  simp only [joinChildren,mem_biUnion,mem_image]

private theorem join_partition (hn : ¬ c.Terminal) {T : Cell P → Finset (Leaf P)}
    (ht : ∀ d ∈ c.children, Partition d (T d)) :
    Partition c (joinChildren c T) := by
  constructor
  · intro p hp
    obtain ⟨d,hd,q,hq,rfl⟩ := mem_join.mp hp
    exact Route.step hn (Cell.mem_children.mp hd) ((ht d hd).route q hq)
  · intro p hp
    obtain ⟨d,hd,q,hq,rfl⟩ := mem_join.mp hp
    exact (ht d hd).terminal q hq
  · intro i hi
    obtain ⟨d,⟨hd,hi'⟩,_⟩ := Cell.children_cover hi
    obtain ⟨p,hp,hp'⟩ := (ht d hd).covers _ hi'
    exact ⟨_,mem_join.mpr ⟨d,hd,p,hp,rfl⟩,hp'⟩
  · intro p hp q hq i hi hj
    obtain ⟨d,hd,p',hp',rfl⟩ := mem_join.mp hp
    obtain ⟨e,he,q',hq',rfl⟩ := mem_join.mp hq
    have hdi := ((ht d hd).inside hp').at_parent hi
    have hei := ((ht e he).inside hq').at_parent hj
    have hde := (Cell.mem_children.mp hd).unique (Cell.mem_children.mp he) hdi hei
    subst e
    have heq := (ht d hd).unique p' hp' q' hq' i hi hj
    rw [heq]

private theorem pushed_inside {T : Cell P → Finset (Leaf P)}
    (ht : ∀ d ∈ c.children, Partition d (T d)) (hd : d ∈ c.children)
    (hp : p ∈ (T d).image (push c d)) : d.At p.cell.lo := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact ((ht d hd).inside hq).at_parent q.cell.lo_at

private def budget (c : Cell P) : ℝ := if c.Terminal then 1 else 4

private theorem child_sum (hd : c.Child d) (hb : (∑ p ∈ S, p.cost) ≤ budget d) :
    (∑ p ∈ S.image (push c d), p.cost) ≤ Cell.allowance (c.added d).card := by
  rw [sum_image (push_injective c d).injOn]
  have he (p : Leaf P) : (push c d p).cost =
      (1 / (((c.added d).card : ℝ)+1)^4) * p.cost := charge_cons _ _
  simp_rw [he]
  rw [← mul_sum]
  by_cases hz : (c.added d).card = 0
  · rw [budget,if_pos (hd.terminal_of_zero hz)] at hb
    simpa [hz,Cell.allowance,edgeCost] using hb
  · have hb' : (∑ p ∈ S, p.cost) ≤ 4 := hb.trans (by unfold budget; split <;> norm_num)
    rw [Cell.allowance,if_neg hz,zero_add,edgeCost,if_neg hz,mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)

private theorem join_bound {T : Cell P → Finset (Leaf P)}
    (ht : ∀ d ∈ c.children, Partition d (T d))
    (hb : ∀ d ∈ c.children, (∑ p ∈ T d, p.cost) ≤ budget d) :
    (∑ p ∈ joinChildren c T, p.cost) ≤ 4 := by
  have hd : (c.children : Set (Cell P)).PairwiseDisjoint
      (fun d => (T d).image (push c d)) := by
    intro d hd e he hne
    apply disjoint_left.mpr
    intro p hp hq
    exact hne ((Cell.mem_children.mp hd).unique (Cell.mem_children.mp he)
      (pushed_inside ht hd hp) (pushed_inside ht he hq))
  rw [joinChildren,sum_biUnion hd]
  exact (sum_le_sum (fun d h => child_sum (Cell.mem_children.mp h) (hb d h))).trans
    c.children_allowance

private theorem build (n : ℕ) (c : Cell P) (h : c.span < n) :
    ∃ S, Partition c S ∧ (∑ p ∈ S, p.cost) ≤ budget c := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    by_cases hc : c.Terminal
    · refine ⟨{⟨c,[]⟩},⟨?_,?_,?_,?_⟩,?_⟩
      · intro p hp
        rw [mem_singleton.mp hp]
        exact Route.root c
      · intro p hp
        rw [mem_singleton.mp hp]
        exact hc
      · intro t ht
        exact ⟨_,mem_singleton.mpr rfl,ht⟩
      · intro p hp q hq _ _ _
        exact (mem_singleton.mp hp).trans (mem_singleton.mp hq).symm
      · simp [Leaf.cost,charge_nil,budget,hc]
    · have smaller (d : Cell P) (hd : d ∈ c.children) : d.span < n :=
        ((Cell.mem_children.mp hd).span_lt hc).trans_le (Nat.le_of_lt_succ h)
      let T := fun d => if hd : d ∈ c.children then
        (ih d (smaller d hd)).choose else ∅
      have hyp (d : Cell P) (hd : d ∈ c.children) :
          Partition d (T d) ∧ (∑ p ∈ T d, p.cost) ≤ budget d := by
        unfold T
        rw [dif_pos hd]
        exact (ih d (smaller d hd)).choose_spec
      have ht := fun d hd => (hyp d hd).1
      exact ⟨joinChildren c T, join_partition hc ht, by
        rw [budget,if_neg hc]
        exact join_bound ht (fun d hd => (hyp d hd).2)⟩

/-- A partition with the original path weights and the sharper bound for a leaf root. -/
theorem partition_exists (c : Cell P) : ∃ S, Charged c S := by
  obtain ⟨S,hp,hb⟩ := build (c.span+1) c (Nat.lt_succ_self _)
  exact ⟨S,hp,hb.trans (by unfold budget; split <;> norm_num)⟩

/-- A canonical choice for arguments which use the partition many times. -/
def leaves (c : Cell P) : Finset (Leaf P) := (partition_exists c).choose

theorem leaves_charged (c : Cell P) : Charged c (leaves c) :=
  (partition_exists c).choose_spec

#print axioms Partition.exactly_one
#print axioms Partition.separated
#print axioms Partition.product_on
#print axioms partition_exists
#print axioms leaves_charged

end LevelProduct
