import LabelTreePlan
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup

/-!
# A leaf order shared by every level

The order is induced by the traversal of a common plan. Each subplan
forms an interval in this order. Its least site can therefore replace
the original block label, preserving equality and giving a monotone
map into the site type itself. This choice uses no sign or stage data.
-/

set_option autoImplicit false
open Finset StageBudgets
open scoped Classical
noncomputable section

namespace LabelTree

variable {V α : Type} {P : ℕ → V → α} {b t : Plan V}

/-- The site type may start out without any distinguished order. -/
theorem Layout.order (h : Layout P t) :
    ∃ o : LinearOrder V, letI := o; t.sites.Pairwise (· < ·) := by
  let r : V → ℕ := fun x => t.sites.idxOf x
  have hi : Function.Injective r :=
    fun x y => (List.idxOf_inj (h.leaves x) (h.leaves y)).mp
  have hp : t.sites.Pairwise (fun v w => r v < r w) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi' hj hij
    unfold r
    rwa [List.idxOf_getElem h.unique i hi',List.idxOf_getElem h.unique j hj]
  exact ⟨LinearOrder.lift' r hi,hp⟩

section Ordered

variable [LinearOrder V] {x y z : V}

/-- Subplans have no holes in the traversal order. -/
theorem between (hb : b.Inside t) (ht : t.sites.Pairwise (· < ·))
    (hx : x ∈ b.sites) (hy : y ∈ t.sites) (hz : z ∈ b.sites)
    (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ b.sites := by
  induction hb with
  | here => exact hy
  | @earlier a d hb ih =>
    obtain ⟨ha,_,hd⟩ := List.pairwise_append.mp ht
    rcases List.mem_append.mp hy with hy | hy
    · exact ih ha hy
    · exact (hyz.not_gt (hd _ (hb.mem hz) _ hy)).elim
  | @child a d hb ih =>
    obtain ⟨_,hd,ha⟩ := List.pairwise_append.mp ht
    rcases List.mem_append.mp hy with hy | hy
    · exact (hxy.not_gt (ha _ hy _ (hb.mem hx))).elim
    · exact ih hd hy

variable [Fintype V]

/-- The first site in the block with the indicated label. -/
def leader (Q : V → α) (v : V) : V :=
  (univ.filter fun w => Q w = Q v).min' ⟨v, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem leader_code (Q : V → α) (v : V) : Q (leader Q v) = Q v := by
  have h : leader Q v ∈ univ.filter (fun w => Q w = Q v) :=
    min'_mem (univ.filter (fun w => Q w = Q v)) ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact (mem_filter.mp h).2

theorem leader_le {Q : V → α} (h : Q x = Q y) : leader Q x ≤ y :=
  min'_le _ _ (mem_filter.mpr ⟨mem_univ y,h.symm⟩)

theorem leader_iff (Q : V → α) (x y : V) : leader Q x = leader Q y ↔ Q x = Q y := by
  constructor
  · intro e
    exact (leader_code Q x).symm.trans ((congrArg Q e).trans (leader_code Q y))
  · intro e
    exact le_antisymm (leader_le (e.trans (leader_code Q y).symm))
      (leader_le (e.symm.trans (leader_code Q x).symm))

theorem Layout.monotone (h : Layout P t) (ht : t.sites.Pairwise (· < ·))
    (j : ℕ) : Monotone (leader (P j)) := by
  intro x y hxy
  have hxx : leader (P j) x ≤ x := leader_le rfl
  rcases le_total x (leader (P j) y) with h'|h'
  · exact hxx.trans h'
  obtain ⟨a,ha,_,hw⟩ := h.block j y
  have hx := between ha ht ((hw _).mpr (leader_code _ y)) (h.leaves x)
    ((hw _).mpr rfl) h' hxy
  exact ((leader_iff _ _ _).mpr ((hw x).mp hx)).le

end Ordered

#print axioms Layout.order
#print axioms Layout.monotone

end LabelTree
