import LevelProductSplit
import LevelProductSwitch

/-!
# Exact endpoints of a recursive refinement

At a splitting node each exceptional predecessor can leave the
active set only once, and each exceptional successor can enter only
once. The child fibers therefore agree with the general switch
partition on these atoms. Every distinct relevant switch contributes
exactly one child in addition to the initial child.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

namespace Cell
variable {P : Type} [Fintype P] [PartialOrder P]
variable {c d : Cell P} {i j t : ℕ}

theorem code_passed (hi : c.At i) (hj : c.At j) :
    c.code i = c.code j ↔ passed (c.pre ∪ c.post) i = passed (c.pre ∪ c.post) j := by
  rw [code_iff,passed_iff]
  have h₁ := hi.1
  have h₂ := hi.2
  have h₃ := hj.1
  have h₄ := hj.2
  constructor
  · rintro ⟨he,hl⟩ t ht
    obtain ⟨x,hx,hs⟩ := mem_switches.mp ht
    rcases mem_union.mp hx with hx | hx
    · have hm : x ∈ c.early i ↔ x ∈ c.early j := by rw [he]
      rw [mem_early,mem_early,and_iff_right hx,and_iff_right hx] at hm
      have hx' := (pre_status hx).1
      omega
    · have hm : x ∈ c.late i ↔ x ∈ c.late j := by rw [hl]
      rw [mem_late,mem_late,and_iff_right hx,and_iff_right hx] at hm
      have hx' := (post_status hx).2.2
      omega
  · intro h
    constructor
    · ext x
      rw [mem_early,mem_early]
      by_cases hx : x ∈ c.pre
      · have hu := h (last x + 1)
          (mem_switches.mpr ⟨x,mem_union_left _ hx,.inr rfl⟩)
        rw [and_iff_right hx,and_iff_right hx]
        omega
      · simp [hx]
    · ext x
      rw [mem_late,mem_late]
      by_cases hx : x ∈ c.post
      · exact and_congr_right (fun _ =>
          h _ (mem_switches.mpr ⟨x,mem_union_right _ hx,.inl rfl⟩))
      · simp [hx]

theorem child_iff_block : c.Child d ↔ c.Block (c.pre ∪ c.post) d := by
  constructor
  · intro h i
    rw [h i]
    exact and_congr_right (fun hi => code_passed hi (h.inside.at_parent d.lo_at))
  · intro h i
    rw [h i]
    exact and_congr_right (fun hi => (code_passed hi (h.inside.at_parent d.lo_at)).symm)

theorem children_cut (c : Cell P) : c.children = c.cut (c.pre ∪ c.post) := by
  ext d
  rw [mem_children,mem_cut,child_iff_block]

def changes (c : Cell P) := c.pre.image (fun x => last x + 1) ∪ c.post.image first

theorem mem_changes : t ∈ c.changes ↔
    (∃ x ∈ c.pre, last x + 1 = t) ∨ (∃ x ∈ c.post, first x = t) := by
  rw [changes,mem_union,mem_image,mem_image]

theorem changes_between (ht : t ∈ c.changes) : c.lo < t ∧ t ≤ c.hi := by
  rcases mem_changes.mp ht with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · obtain ⟨_,h₁,h₂⟩ := pre_status hx
    omega
  · exact ⟨(post_status hx).1,(post_status hx).2.1⟩

theorem switches_inside (c : Cell P) :
    (switches (c.pre ∪ c.post)).filter c.At = c.changes := by
  ext t
  rw [mem_filter,mem_switches]
  constructor
  · rintro ⟨⟨x,hx,hs⟩,hl,hr⟩
    apply mem_changes.mpr
    rcases mem_union.mp hx with hx | hx
    · have he := (pre_status hx).1
      exact .inl ⟨x,hx,by omega⟩
    · have he := (post_status hx).2.2
      exact .inr ⟨x,hx,by omega⟩
  · intro ht
    have hb := changes_between ht
    refine ⟨?_,hb.1.le,hb.2⟩
    rcases mem_changes.mp ht with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact ⟨x,mem_union_left _ hx,.inr rfl⟩
    · exact ⟨x,mem_union_right _ hx,.inl rfl⟩

theorem children_starts (c : Cell P) :
    c.children.image Cell.lo = insert c.lo c.changes := by
  rw [children_cut,cut_starts,switches_inside]

theorem children_size (c : Cell P) : c.children.card = c.changes.card + 1 := by
  have hn : c.lo ∉ c.changes := fun h => lt_irrefl _ (changes_between h).1
  rw [children_cut,cut_size,switches_inside,card_insert_of_notMem hn]

theorem children_bound (c : Cell P) : c.children.card ≤ c.pre.card + c.post.card + 1 := by
  rw [children_size]
  exact Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) _

end Cell

#print axioms Cell.code_passed
#print axioms Cell.children_cut
#print axioms Cell.children_starts
#print axioms Cell.children_size
#print axioms Cell.children_bound

end LevelProduct
