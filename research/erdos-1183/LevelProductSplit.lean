import LevelProductCell

/-!
# The canonical split of an interval of levels

Inside a parent cell the active predecessors of the persistent set can
only disappear and the active successors can only appear. Their two
counts determine both sets, so the nonempty fibers of the counts are
exactly the maximal consecutive intervals of constant exceptional
activity. They partition the levels, with no arbitrary choices of cuts.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

namespace Cell
variable {P : Type} [Fintype P] [PartialOrder P] {c d e : Cell P} {i j t : ℕ} {x : P}

def early (c : Cell P) (t : ℕ) : Finset P := c.pre.filter (fun x => t ≤ last x)
def late (c : Cell P) (t : ℕ) : Finset P := c.post.filter (fun x => first x ≤ t)
def code (c : Cell P) (t : ℕ) := ((c.early t).card, (c.late t).card)

theorem mem_early : x ∈ c.early t ↔ x ∈ c.pre ∧ t ≤ last x := mem_filter
theorem mem_late : x ∈ c.late t ↔ x ∈ c.post ∧ first x ≤ t := mem_filter

theorem early_anti (c : Cell P) (h : i ≤ j) : c.early j ⊆ c.early i := by
  intro x hx
  obtain ⟨hp,hl⟩ := mem_early.mp hx
  exact mem_early.mpr ⟨hp,h.trans hl⟩

theorem late_mono (c : Cell P) (h : i ≤ j) : c.late i ⊆ c.late j := by
  intro x hx
  obtain ⟨hp,hl⟩ := mem_late.mp hx
  exact mem_late.mpr ⟨hp,hl.trans h⟩

theorem code_iff : c.code i = c.code j ↔ c.early i = c.early j ∧ c.late i = c.late j := by
  constructor
  · intro h
    have hp : (c.early i).card = (c.early j).card := congrArg Prod.fst h
    have hq : (c.late i).card = (c.late j).card := congrArg Prod.snd h
    rcases le_total i j with h | h
    · exact ⟨(eq_of_subset_of_card_le (c.early_anti h) hp.le).symm,
        eq_of_subset_of_card_le (c.late_mono h) hq.ge⟩
    · exact ⟨eq_of_subset_of_card_le (c.early_anti h) hp.ge,
        (eq_of_subset_of_card_le (c.late_mono h) hq.le).symm⟩
  · rintro ⟨hp,hq⟩
    rw [code,code,hp,hq]

theorem code_between (hi : i ≤ t) (hj : t ≤ j) (h : c.code i = c.code j) :
    c.code t = c.code i := by
  obtain ⟨hp,hq⟩ := code_iff.mp h
  apply code_iff.mpr
  exact ⟨Subset.antisymm (c.early_anti hi) (hp.symm ▸ c.early_anti hj),
    Subset.antisymm (hq.symm ▸ c.late_mono hj) (c.late_mono hi)⟩

theorem code_boundary (h : ¬ c.Terminal) : c.code c.lo ≠ c.code c.hi := by
  intro he
  obtain ⟨hp,hq⟩ := code_iff.mp he
  apply h
  apply terminal_iff.mpr
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    have hs := pre_status hx
    have hm : x ∈ c.early c.lo := mem_early.mpr ⟨hx,hs.2.1⟩
    rw [hp] at hm
    exact hs.2.2.not_ge (mem_early.mp hm).2
  · apply eq_empty_of_forall_notMem
    intro x hx
    have hs := post_status hx
    have hm : x ∈ c.late c.hi := mem_late.mpr ⟨hx,hs.2.1⟩
    rw [← hq] at hm
    exact hs.1.not_ge (mem_late.mp hm).2

/-- A child contains the entire fiber through its lower endpoint. -/
def Child (c d : Cell P) : Prop :=
  ∀ i, d.At i ↔ c.At i ∧ c.code i = c.code d.lo

theorem Child.inside (h : c.Child d) : d.Inside c :=
  ⟨((h _).mp d.lo_at).1.1, ((h _).mp d.hi_at).1.2⟩

theorem Child.code_eq (h : c.Child d) (ht : d.At t) : c.code t = c.code d.lo :=
  ((h _).mp ht).2

theorem Child.span_lt (h : c.Child d) (hnt : ¬ c.Terminal) : d.span < c.span := by
  have h₁ := h.inside.1
  have h₂ := h.inside.2
  have he := h.code_eq d.hi_at
  have hn := code_boundary hnt
  have ho := d.ordered
  unfold span
  by_contra hc
  rw [show d.hi = c.hi by omega,show d.lo = c.lo by omega] at he
  exact hn he.symm

theorem Child.eq_of_code (h : c.Child d) (h' : c.Child e) (he : c.code d.lo = c.code e.lo) :
    d = e := by
  apply ext_levels
  intro t
  rw [h t,h' t,he]

theorem Child.unique (h : c.Child d) (h' : c.Child e) (hd : d.At t) (he : e.At t) :
    d = e :=
  h.eq_of_code h' ((h.code_eq hd).symm.trans (h'.code_eq he))

theorem Child.separate (h : c.Child d) (h' : c.Child e) (hne : d ≠ e) :
    d.hi < e.lo ∨ e.hi < d.lo := by
  by_cases h₁ : d.hi < e.lo
  · exact .inl h₁
  by_cases h₂ : e.hi < d.lo
  · exact .inr h₂
  rcases le_total d.lo e.lo with hd | he
  · exact (hne (h.unique h' ⟨hd,le_of_not_gt h₁⟩ e.lo_at)).elim
  · exact (hne (h.unique h' d.lo_at ⟨he,le_of_not_gt h₂⟩)).elim

theorem exists_child (ht : c.At t) : ∃ d, c.Child d ∧ d.At t := by
  let S := c.levels.filter (fun i => c.code i = c.code t)
  have hm (i : ℕ) : i ∈ S ↔ c.At i ∧ c.code i = c.code t := by
    unfold S
    rw [mem_filter,mem_levels]
  have hne : S.Nonempty := ⟨t,(hm t).mpr ⟨ht,rfl⟩⟩
  have hL := (hm _).mp (min'_mem S hne)
  have hR := (hm _).mp (max'_mem S hne)
  let d : Cell P := ⟨S.min' hne,S.max' hne,min'_le _ _ (max'_mem S hne),hR.1.bound⟩
  have hiff (i : ℕ) : d.At i ↔ i ∈ S := by
    constructor
    · rintro ⟨h₁,h₂⟩
      apply (hm i).mpr
      refine ⟨⟨hL.1.1.trans h₁,h₂.trans hR.1.2⟩,?_⟩
      exact (code_between h₁ h₂ (hL.2.trans hR.2.symm)).trans hL.2
    · intro hi
      exact ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  refine ⟨d,?_,(hiff t).mpr ((hm t).mpr ⟨ht,rfl⟩)⟩
  intro i
  have he : c.code d.lo = c.code t := hL.2
  rw [hiff i, hm i, he]

def children (c : Cell P) : Finset (Cell P) :=
  c.levels.attach.image (fun t => (exists_child (mem_levels.mp t.property)).choose)

theorem mem_children : d ∈ c.children ↔ c.Child d := by
  constructor
  · intro h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact (exists_child (mem_levels.mp t.property)).choose_spec.1
  · intro h
    let t : c.levels := ⟨d.lo,mem_levels.mpr (h.inside.at_parent d.lo_at)⟩
    have h' := (exists_child (mem_levels.mp t.property)).choose_spec
    exact mem_image.mpr ⟨t,mem_attach _ _, h'.1.unique h h'.2 d.lo_at⟩

theorem children_cover (ht : c.At t) : ∃! d, d ∈ c.children ∧ d.At t := by
  obtain ⟨d,hd,ht'⟩ := exists_child ht
  exact ⟨d,⟨mem_children.mpr hd,ht'⟩,
    fun _ he => (mem_children.mp he.1).unique hd he.2 ht'⟩

/-- Newly persistent atoms, including atoms that were not exceptional. -/
def added (c d : Cell P) := d.H \ c.H

theorem mem_added : x ∈ c.added d ↔ x ∈ d.H ∧ x ∉ c.H := mem_sdiff

theorem Child.early_added (h : c.Child d) : c.early d.lo ⊆ c.added d := by
  intro x hx
  have he := (code_iff.mp (h.code_eq d.hi_at)).1
  have hlast := (mem_early.mp (show x ∈ c.early d.hi by rwa [he])).2
  have hp := (mem_early.mp hx).1
  exact mem_added.mpr ⟨mem_H.mpr ⟨(pre_status hp).1.le.trans h.inside.1,hlast⟩,
    (mem_Pre.mp hp).2.1⟩

theorem Child.late_added (h : c.Child d) : c.late d.lo ⊆ c.added d := by
  intro x hx
  obtain ⟨hp,hfirst⟩ := mem_late.mp hx
  exact mem_added.mpr ⟨mem_H.mpr ⟨hfirst,h.inside.2.trans (post_status hp).2.2.le⟩,
    (mem_Post.mp hp).2.1⟩

/-- Every predecessor or successor in the parent is fixed or persistent in the child. -/
theorem Child.cross (h : c.Child d) : Parallel c.H d.Q := by
  intro y hy x hx
  obtain ⟨hw, hn⟩ := mem_Q.mp hx
  obtain ⟨hw',hn'⟩ := mem_Q.mp (h.inside.moving hx)
  have he := (code_iff.mp (h.code_eq d.hi_at)).2
  constructor
  · intro hyx
    have hp : x ∈ c.post := mem_Post.mpr ⟨hw',hn',y,hy,hyx⟩
    have hm : x ∈ c.late d.hi := mem_late.mpr ⟨hp,(mem_whole.mp hw).1⟩
    rw [he] at hm
    exact hn (mem_added.mp (h.late_added hm)).1
  · intro hxy
    have hp : x ∈ c.pre := mem_Pre.mpr ⟨hw',hn',y,hy,hxy⟩
    have hm : x ∈ c.early d.lo := mem_early.mpr ⟨hp,(mem_whole.mp hw).2⟩
    exact hn (mem_added.mp (h.early_added hm)).1

theorem Child.terminal_of_zero (h : c.Child d) (hz : (c.added d).card = 0) : d.Terminal := by
  have he := card_eq_zero.mp hz
  have hsub : d.H ⊆ c.H := by
    intro x hx
    by_contra hn
    have hm : x ∈ c.added d := mem_added.mpr ⟨hx,hn⟩
    rw [he] at hm
    exact notMem_empty _ hm
  exact h.cross.mono hsub Subset.rfl

/-- Met in any descendant after the first split, further additions
are incomparable with the original persistent factor. -/
theorem Child.later_free (h : c.Child d) (he : e.Inside d) :
    e.H \ d.H ⊆ Free e.H c.H := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hq := mem_Q.mpr (show x ∈ d.whole ∧ x ∉ d.H from
    ⟨he.whole_sub (e.H_whole hx),hn⟩)
  exact mem_Free.mpr ⟨hx,fun _ hy => (h.cross hy hq).symm⟩

end Cell

#print axioms Cell.children_cover
#print axioms Cell.Child.span_lt
#print axioms Cell.Child.cross
#print axioms Cell.Child.terminal_of_zero
#print axioms Cell.Child.later_free

end LevelProduct
