import LevelProductFactors

/-!
# The central product of a convex persistent set

Within a free set W and a convex subset H, require the predecessors
of H outside H and forbid its successors outside H. The remaining
choices are an arbitrary ideal of H and an independent ideal of the
atoms incomparable with H. The construction works both in a shifted
interval and in an induced order. It also describes all failures to
obey the central choices.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] {W H T I K L R : Finset P} {x y : P}

def OrderConvex (H : Finset P) : Prop :=
  ∀ ⦃x y z⦄, x ∈ H → z ∈ H → x ≤ y → y ≤ z → y ∈ H

def Pre (W H : Finset P) : Finset P :=
  W.filter (fun x => x ∉ H ∧ ∃ y ∈ H, x ≤ y)

def Post (W H : Finset P) : Finset P :=
  W.filter (fun x => x ∉ H ∧ ∃ y ∈ H, y ≤ x)

def Free (W H : Finset P) : Finset P :=
  W.filter (fun x => ∀ y ∈ H, ¬ x ≤ y ∧ ¬ y ≤ x)

theorem mem_Pre : x ∈ Pre W H ↔ x ∈ W ∧ x ∉ H ∧ ∃ y ∈ H, x ≤ y := mem_filter

theorem mem_Post : x ∈ Post W H ↔ x ∈ W ∧ x ∉ H ∧ ∃ y ∈ H, y ≤ x := mem_filter

theorem mem_Free : x ∈ Free W H ↔ x ∈ W ∧ ∀ y ∈ H, ¬ x ≤ y ∧ ¬ y ≤ x := mem_filter

theorem free_apart (W H : Finset P) : Parallel H (Free W H) :=
  fun x hx _ hy => ((mem_Free.mp hy).2 x hx).symm

theorem free_subset (W H : Finset P) : Free W H ⊆ W := filter_subset _ _

theorem free_not_mem (h : x ∈ Free W H) : x ∉ H :=
  fun hx => ((mem_Free.mp h).2 x hx).1 le_rfl

theorem pre_post_disjoint (hv : OrderConvex H) : Disjoint (Pre W H) (Post W H) := by
  apply disjoint_left.mpr
  intro z hp hq
  obtain ⟨_, hn, u, hu, hzu⟩ := mem_Pre.mp hp
  obtain ⟨_, _, v, hv', hvz⟩ := mem_Post.mp hq
  exact hn (hv hv' hu hvz hzu)

theorem pre_down (hv : OrderConvex H) (hx : x ∈ W) (hy : y ∈ Pre W H) (hxy : x ≤ y) :
    x ∈ Pre W H := by
  obtain ⟨_, hn, z, hz, hyz⟩ := mem_Pre.mp hy
  exact mem_Pre.mpr ⟨hx, fun h => hn (hv h hz hxy hyz), z, hz, hxy.trans hyz⟩

theorem post_up (hv : OrderConvex H) (hx : x ∈ W) (hy : y ∈ Post W H) (hyx : y ≤ x) :
    x ∈ Post W H := by
  obtain ⟨_, hn, z, hz, hzy⟩ := mem_Post.mp hy
  exact mem_Post.mpr ⟨hx, fun h => hn (hv hz h hzy hyx), z, hz, hzy.trans hyx⟩

theorem pre_free_disjoint (W H : Finset P) : Disjoint (Pre W H) (H ∪ Free W H) := by
  apply disjoint_left.mpr
  intro x hp hy
  obtain ⟨_, hn, y, h, hxy⟩ := mem_Pre.mp hp
  rcases mem_union.mp hy with hx | hx
  · exact hn hx
  · exact ((mem_Free.mp hx).2 y h).1 hxy

theorem post_free_disjoint (W H : Finset P) : Disjoint (Post W H) (H ∪ Free W H) := by
  apply disjoint_left.mpr
  intro x hp hy
  obtain ⟨_, hn, y, h, hyx⟩ := mem_Post.mp hp
  rcases mem_union.mp hy with hx | hx
  · exact hn hx
  · exact ((mem_Free.mp hx).2 y h).2 hyx

theorem classify (hx : x ∈ W) (hn : x ∉ H) :
    x ∈ Pre W H ∨ x ∈ Post W H ∨ x ∈ Free W H := by
  by_cases hp : x ∈ Pre W H
  · exact .inl hp
  by_cases hq : x ∈ Post W H
  · exact .inr (.inl hq)
  refine .inr (.inr (mem_Free.mpr ⟨hx, ?_⟩))
  intro y hy
  exact ⟨fun h => hp (mem_Pre.mpr ⟨hx, hn, y, hy, h⟩),
    fun h => hq (mem_Post.mpr ⟨hx, hn, y, hy, h⟩)⟩

/-- The same construction works when W is an arbitrary induced order. -/
theorem central_local (hv : OrderConvex H) (hh : H ⊆ W)
    (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals (Free W H)) :
    fill (Pre W H) I K ∈ localIdeals W := by
  have h₁ := mem_local.mp hi
  have h₂ := mem_local.mp hk
  refine mem_local.mpr ⟨union_subset (filter_subset _ _)
    (union_subset (h₁.1.trans hh) (h₂.1.trans (free_subset _ _))), ?_⟩
  intro p q hp hq hpq
  apply mem_fill.mpr
  rcases mem_fill.mp hq with hq | hq | hq
  · exact .inl (pre_down hv hp hq hpq)
  · by_cases h : p ∈ H
    · exact .inr (.inl (h₁.2 h hq hpq))
    · exact .inl (mem_Pre.mpr ⟨hp, h, q, h₁.1 hq, hpq⟩)
  · have hqf := (mem_Free.mp (h₂.1 hq)).2
    have hp' : p ∉ H := fun h => (hqf p h).2 hpq
    rcases classify hp hp' with h | h | h
    · exact .inl h
    · obtain ⟨_,_,z,hz,hzp⟩ := mem_Post.mp h
      exact ((hqf z hz).2 (hzp.trans hpq)).elim
    · exact .inr (.inr (h₂.2 h hq hpq))

theorem central_mass (a : P → ℕ) (hi : I ∈ localIdeals H)
    (hk : K ∈ localIdeals (Free W H)) :
    mass a (fill (Pre W H) I K) = mass a (Pre W H) + mass a I + mass a K := by
  have hi' := (mem_local.mp hi).1
  have hk' := (mem_local.mp hk).1
  unfold mass fill
  rw [sum_union ((pre_free_disjoint W H).mono_right (union_subset_union hi' hk')),
    sum_union ((free_apart W H).disjoint.mono hi' hk'), add_assoc]

variable [Fintype P]

theorem convex_gap (hL : L ∈ ideals P) (hR : R ∈ ideals P) (hw : IsGap L R W) :
    OrderConvex W := by
  intro x y z hx hz hxy hyz
  apply (hw y).mpr
  exact ⟨mem_ideals.mp hR ((hw z).mp hz).1 hyz,
    fun h => ((hw x).mp hx).2 (mem_ideals.mp hL h hxy)⟩

/-- The central interval is obtained by adjoining all required predecessors
to the lower endpoint and deleting all forbidden successors from the upper. -/
theorem central_factor (hL : L ∈ ideals P) (hR : R ∈ ideals P)
    (hlr : L ⊆ R) (hw : IsGap L R W) (hv : OrderConvex H) (hh : H ⊆ W) :
    Factor (L ∪ Pre W H) (R \ Post W H) H (Free W H) := by
  refine ⟨mem_ideals.mpr ?_, mem_ideals.mpr ?_, ?_, ?_, free_apart W H⟩
  · intro x y hy hxy
    rcases mem_union.mp hy with hy | hy
    · exact mem_union_left _ (mem_ideals.mp hL hy hxy)
    by_cases hx : x ∈ L
    · exact mem_union_left _ hx
    have hxw := (hw x).mpr ⟨mem_ideals.mp hR ((hw y).mp (mem_Pre.mp hy).1).1 hxy, hx⟩
    exact mem_union_right _ (pre_down hv hxw hy hxy)
  · intro x y hy hxy
    obtain ⟨hyr, hyn⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨mem_ideals.mp hR hyr hxy, ?_⟩
    intro hp
    have hxn := ((hw x).mp (mem_Post.mp hp).1).2
    have hyw := (hw y).mpr ⟨hyr, fun h => hxn (mem_ideals.mp hL h hxy)⟩
    exact hyn (post_up hv hyw hp hxy)
  · intro x hx
    rcases mem_union.mp hx with hl | hp
    · exact mem_sdiff.mpr ⟨hlr hl, fun h => ((hw x).mp (mem_Post.mp h).1).2 hl⟩
    · exact mem_sdiff.mpr ⟨((hw x).mp (mem_Pre.mp hp).1).1,
        disjoint_left.mp (pre_post_disjoint hv) hp⟩
  · intro x
    constructor
    · intro h
      have hxw := union_subset hh (free_subset W H) h
      obtain ⟨hxr,hxl⟩ := (hw x).mp hxw
      exact ⟨mem_sdiff.mpr ⟨hxr, disjoint_right.mp (post_free_disjoint W H) h⟩,
        fun hm => (mem_union.mp hm).elim hxl (disjoint_right.mp (pre_free_disjoint W H) h)⟩
    · rintro ⟨hr, hn⟩
      obtain ⟨hxr, hnp⟩ := mem_sdiff.mp hr
      have hxw := (hw x).mpr ⟨hxr, fun h => hn (mem_union_left _ h)⟩
      by_cases hhx : x ∈ H
      · exact mem_union_left _ hhx
      rcases classify hxw hhx with h | h | h
      · exact (hn (mem_union_right _ h)).elim
      · exact (hnp h).elim
      · exact mem_union_right _ h

theorem central_criterion (hi : I ∈ interval L R) :
    I ∈ interval (L ∪ Pre W H) (R \ Post W H) ↔ Pre W H ⊆ I ∧ Disjoint (Post W H) I := by
  obtain ⟨hd,hli,hir⟩ := mem_interval.mp hi
  constructor
  · intro h
    obtain ⟨_,h₁,h₂⟩ := mem_interval.mp h
    exact ⟨subset_union_right.trans h₁,disjoint_right.mpr (fun _ hx => (mem_sdiff.mp (h₂ hx)).2)⟩
  · rintro ⟨hp,hq⟩
    exact mem_interval.mpr ⟨hd,union_subset hli hp,
      fun _ hx => mem_sdiff.mpr ⟨hir hx,disjoint_right.mp hq hx⟩⟩

/-- The exceptional decision fixes every comparable member of the persistent set. -/
theorem pre_forced (hv : OrderConvex H) (hi : I ∈ ideals P)
    (hp : x ∈ Pre W H) (hn : x ∉ I) (hy : y ∈ H) (h : x ≤ y ∨ y ≤ x) : y ∉ I := by
  have h' : ¬ y ≤ x := fun hxy =>
    disjoint_left.mp (pre_post_disjoint hv) hp
      (mem_Post.mpr ⟨(mem_Pre.mp hp).1, (mem_Pre.mp hp).2.1, y, hy, hxy⟩)
  exact fun hI => hn (mem_ideals.mp hi hI (h.resolve_right h'))

theorem post_forced (hv : OrderConvex H) (hi : I ∈ ideals P)
    (hp : x ∈ Post W H) (hx : x ∈ I) (hy : y ∈ H) (h : x ≤ y ∨ y ≤ x) : y ∈ I := by
  have h' : ¬ x ≤ y := fun hxy =>
    disjoint_right.mp (pre_post_disjoint hv) hp
      (mem_Pre.mpr ⟨(mem_Post.mp hp).1, (mem_Post.mp hp).2.1, y, hy, hxy⟩)
  exact mem_ideals.mp hi hx (h.resolve_left h')

#print axioms central_local
#print axioms central_mass
#print axioms central_factor
#print axioms central_criterion
#print axioms pre_forced
#print axioms post_forced

end LevelProduct
