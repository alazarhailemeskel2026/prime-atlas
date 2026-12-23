import MonitorListsTests
import MonitorMergeSlice

/-!
# Geometry of the monitor supports

A whole record is contained in one block. Joining arbitrarily many
such records at an allowed anchor preserves that property, including
cases in which the anchor does not contribute a current factor.
-/

set_option autoImplicit false
open Finset MonitorMerge
open scoped Classical
noncomputable section
namespace MonitorLists.Family

variable {α V β δ : Type} (P : Family α V β)
variable {p : ℝ → V → δ} {j t : ℕ} {c A H : ℝ}
variable (hc : -1 < c ∧ c < 1) (W : P.Plans t A H)

/-- Tests for one class, conditional on the earlier history. -/
structure Geometry (p : ℝ → V → δ) (j : ℕ) : Prop where
  block : ∀ w ∈ P.R, ∀ u ∈ P.anchor w, ∀ v ∈ P.anchor w,
    p (2 * (P.m:ℝ) ^ (1.001:ℝ)) u = p (2 * (P.m:ℝ) ^ (1.001:ℝ)) v
  sep : (P.m:ℝ) ^ (0.76:ℝ) / 2 ≤ (2^j : ℕ) ∨
    ∀ u v : V, p ((P.m:ℝ) ^ (0.80:ℝ) / 4) u = p ((P.m:ℝ) ^ (0.80:ℝ) / 4) v →
      P.cls u = P.cls v

variable (h : P.Geometry p j)
include h

theorem list_block {v : V} {l : List α} (hl : valid (P.data v).step l)
    {u : V} (hu : u ∈ P.listSites v l) :
    p (2 * (P.m:ℝ) ^ (1.001:ℝ)) u = p (2 * (P.m:ℝ) ^ (1.001:ℝ)) v := by
  obtain ⟨w,hw,hv⟩ := mem_biUnion.mp (P.list_anchor hl hu)
  exact h.block w (P.mem hw) u (P.through_iff.mp hw).2 v hv

variable [Fintype V]

theorem joint_block {r : Test V} (hr : r ∈ P.ordinary hc A ∪ P.sheets hc W) :
    Local p P.m r := by
  intro u hu v hv
  rcases mem_union.mp hr with ho|hs
  · obtain ⟨w,hw,he⟩ := P.single_member hc ho
    rw [he] at hu hv
    exact h.block w hw u (P.sub w hw hu) v (P.sub w hw hv)
  · obtain ⟨a,l,hvld,_,he⟩ := P.sheet_member hc W hs
    rw [he] at hu hv
    exact (P.list_block h hvld hu).trans (P.list_block h hvld hv).symm

theorem joint_sep {r : Test V} (hr : r ∈ P.ordinary hc A ∪ P.sheets hc W) :
    StageRaw.SeparatedAt p (2^j) P.m r.sites := by
  have hi : Set.InjOn P.cls r.sites := by
    rcases mem_union.mp hr with ho|hs
    · obtain ⟨w,hw,he⟩ := P.single_member hc ho
      rw [he]
      exact P.inj w hw
    · obtain ⟨a,l,_,_,he⟩ := P.sheet_member hc W hs
      rw [he]
      exact P.list_separated a l
  refine h.sep.imp_right ?_
  intro href u hu v hv he
  exact hi hu hv (href u v he)

omit h in
theorem joint_live {r : Test V} (hr : r ∈ P.ordinary hc A ∪ P.sheets hc W) :
    r.sites.Nonempty := by
  rcases mem_union.mp hr with ho|hs
  · exact (live_iff.mp ho).2
  · exact (live_iff.mp hs).2

#print axioms joint_block
#print axioms joint_sep
end MonitorLists.Family
