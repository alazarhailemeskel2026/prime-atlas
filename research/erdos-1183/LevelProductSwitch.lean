import LevelProductExceptions

/-!
# Cutting an arbitrary cell at selected switches

For any set of atoms K, each distinct switch of a member of K in the
interior or at the final level begins one new component. This includes
coincident switches only once. Every member of K has a constant status
on each component, so all moving sets are disjoint from K.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

namespace Cell
variable {P : Type} [Fintype P] [PartialOrder P] {c d e : Cell P}
variable {K : Finset P} {x : P} {i j t : ℕ}

def switches (K : Finset P) := K.image first ∪ K.image (fun x => last x + 1)

theorem mem_switches : i ∈ switches K ↔
    ∃ x ∈ K, i = first x ∨ i = last x + 1 := by
  rw [switches,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨x,hx,.inl rfl⟩
    · exact ⟨x,hx,.inr rfl⟩
  · rintro ⟨x,hx,rfl | rfl⟩
    · exact .inl ⟨x,hx,rfl⟩
    · exact .inr ⟨x,hx,rfl⟩

theorem card_switches (K : Finset P) : (switches K).card ≤ 2 * K.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

def passed (K : Finset P) (t : ℕ) := (switches K).filter (· ≤ t)

theorem passed_iff : passed K i = passed K j ↔
    ∀ t ∈ switches K, (t ≤ i ↔ t ≤ j) := by
  constructor
  · intro h t ht
    have he : t ∈ passed K i ↔ t ∈ passed K j := by rw [h]
    simpa only [passed,mem_filter,ht,true_and] using he
  · intro h
    ext t
    rw [passed,passed,mem_filter,mem_filter]
    by_cases ht : t ∈ switches K
    · rw [h t ht]
    · simp [ht]

theorem passed_between (hi : i ≤ t) (hj : t ≤ j) (h : passed K i = passed K j) :
    passed K t = passed K i := by
  apply passed_iff.mpr
  exact fun u hu => ⟨fun hut => (passed_iff.mp h _ hu).mpr (hut.trans hj),
    fun hui => hui.trans hi⟩

def Block (c : Cell P) (K : Finset P) (d : Cell P) : Prop :=
  ∀ i, d.At i ↔ c.At i ∧ passed K i = passed K d.lo

theorem Block.inside (h : c.Block K d) : d.Inside c :=
  ⟨((h _).mp d.lo_at).1.1,((h _).mp d.hi_at).1.2⟩

theorem Block.passed_eq (h : c.Block K d) (ht : d.At t) :
    passed K t = passed K d.lo := ((h _).mp ht).2

theorem Block.unique (h : c.Block K d) (h' : c.Block K e) (hd : d.At t) (he : e.At t) :
    d = e := by
  apply ext_levels
  intro i
  rw [h i,h' i,← h.passed_eq hd,← h'.passed_eq he]

theorem Block.separate (h : c.Block K d) (h' : c.Block K e) (hne : d ≠ e) :
    d.hi < e.lo ∨ e.hi < d.lo := by
  by_cases h₁ : d.hi < e.lo
  · exact .inl h₁
  by_cases h₂ : e.hi < d.lo
  · exact .inr h₂
  rcases le_total d.lo e.lo with hd | he
  · exact (hne (h.unique h' ⟨hd,le_of_not_gt h₁⟩ e.lo_at)).elim
  · exact (hne (h.unique h' d.lo_at ⟨he,le_of_not_gt h₂⟩)).elim

theorem exists_block (K : Finset P) (ht : c.At t) : ∃ d, c.Block K d ∧ d.At t := by
  let S := c.levels.filter (fun i => passed K i = passed K t)
  have hm (i : ℕ) : i ∈ S ↔ c.At i ∧ passed K i = passed K t := by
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
      exact (passed_between h₁ h₂ (hL.2.trans hR.2.symm)).trans hL.2
    · intro hi
      exact ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  refine ⟨d,?_,(hiff t).mpr ((hm t).mpr ⟨ht,rfl⟩)⟩
  intro i
  have he : passed K d.lo = passed K t := hL.2
  rw [hiff i,hm i,he]

def cut (c : Cell P) (K : Finset P) : Finset (Cell P) :=
  c.levels.attach.image (fun t => (exists_block K (mem_levels.mp t.property)).choose)

theorem mem_cut : d ∈ c.cut K ↔ c.Block K d := by
  constructor
  · intro h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact (exists_block K (mem_levels.mp t.property)).choose_spec.1
  · intro h
    let t : c.levels := ⟨d.lo,mem_levels.mpr (h.inside.at_parent d.lo_at)⟩
    have h' := (exists_block K (mem_levels.mp t.property)).choose_spec
    exact mem_image.mpr ⟨t,mem_attach _ _,h'.1.unique h h'.2 d.lo_at⟩

theorem cut_cover (K : Finset P) (ht : c.At t) : ∃! d, d ∈ c.cut K ∧ d.At t := by
  obtain ⟨d,hd,ht'⟩ := exists_block K ht
  exact ⟨d,⟨mem_cut.mpr hd,ht'⟩,fun _ he => (mem_cut.mp he.1).unique hd he.2 ht'⟩

theorem cut_separated (c : Cell P) (K : Finset P) : Separated (c.cut K) id :=
  fun _ hd _ he hne => (mem_cut.mp hd).separate (mem_cut.mp he) hne

theorem cut_inside (h : d ∈ c.cut K) : d.Inside c := (mem_cut.mp h).inside

theorem cut_switch_start (h : d ∈ c.cut K) (ht : d.At t) (hs : t ∈ switches K) :
    d.lo = t :=
  le_antisymm ht.1 ((passed_iff.mp ((mem_cut.mp h).passed_eq ht) t hs).mp le_rfl)

theorem cut_lo (h : d ∈ c.cut K) : d.lo = c.lo ∨
    ∃ x ∈ K, d.lo = first x ∨ d.lo = last x + 1 := by
  by_cases hl : d.lo = c.lo
  · exact .inl hl
  right
  apply mem_switches.mp
  by_contra hs
  obtain ⟨hp,hq⟩ := (cut_inside h).at_parent d.lo_at
  have ht : c.At (d.lo-1) := ⟨by omega,by omega⟩
  have he : passed K (d.lo-1) = passed K d.lo := by
    apply passed_iff.mpr
    intro u hu
    have hn : u ≠ d.lo := fun h => hs (h ▸ hu)
    omega
  have hi := ((mem_cut.mp h _).mpr ⟨ht,he⟩).1
  omega

theorem cut_hi (h : d ∈ c.cut K) : d.hi = c.hi ∨
    ∃ x ∈ K, d.hi + 1 = first x ∨ d.hi + 1 = last x + 1 := by
  by_cases hh : d.hi = c.hi
  · exact .inl hh
  right
  apply mem_switches.mp
  by_contra hs
  obtain ⟨hp,hq⟩ := (cut_inside h).at_parent d.hi_at
  have ht : c.At (d.hi+1) := ⟨by omega,by omega⟩
  have he : passed K (d.hi+1) = passed K d.hi := by
    apply passed_iff.mpr
    intro u hu
    have hn : u ≠ d.hi + 1 := fun h => hs (h ▸ hu)
    omega
  have hi := ((mem_cut.mp h _).mpr
    ⟨ht,he.trans ((mem_cut.mp h).passed_eq d.hi_at)⟩).2
  omega

theorem cut_status (h : d ∈ c.cut K) (hx : x ∈ K) (hi : d.At i) (hj : d.At j) :
    (x ∈ B P i ↔ x ∈ B P j) ∧ (x ∈ A P i ↔ x ∈ A P j) ∧
    (x ∈ U P i ↔ x ∈ U P j) := by
  have he := passed_iff.mp (((mem_cut.mp h).passed_eq hi).trans
    ((mem_cut.mp h).passed_eq hj).symm)
  have hl := he (first x) (mem_switches.mpr ⟨x,hx,.inl rfl⟩)
  have hr := he (last x + 1) (mem_switches.mpr ⟨x,hx,.inr rfl⟩)
  rw [B_switch hi.bound,B_switch hj.bound,A_switch,A_switch,U_switch hi.bound,U_switch hj.bound]
  omega

theorem cut_disjoint (h : d ∈ c.cut K) : Disjoint d.Q K := by
  apply disjoint_left.mpr
  intro x hm hx
  rcases Q_switch hm with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact hl.ne (cut_switch_start h ⟨hl.le,hr⟩ (mem_switches.mpr ⟨x,hx,.inl rfl⟩))
  · exact hl.ne (cut_switch_start h ⟨hl.le,hr⟩ (mem_switches.mpr ⟨x,hx,.inr rfl⟩))

theorem cut_persistent (h : d ∈ c.cut K) (hx : x ∈ K) (ht : d.At t) (ha : x ∈ U P t) :
    x ∈ d.H := by
  by_contra hn
  exact disjoint_left.mp (cut_disjoint h) (mem_Q.mpr ⟨active_whole ht ha,hn⟩) hx

theorem cut_starts (c : Cell P) (K : Finset P) :
    (c.cut K).image Cell.lo = insert c.lo ((switches K).filter c.At) := by
  ext t
  rw [mem_image,mem_insert,mem_filter]
  constructor
  · rintro ⟨d,hd,rfl⟩
    rcases cut_lo hd with hl | hs
    · exact .inl hl
    · exact .inr ⟨mem_switches.mpr hs,(cut_inside hd).at_parent d.lo_at⟩
  · rintro (rfl | ⟨hs,ht⟩)
    · obtain ⟨d,⟨hd,ht⟩,_⟩ := cut_cover K c.lo_at
      exact ⟨d,hd,le_antisymm ht.1 (cut_inside hd).1⟩
    · obtain ⟨d,⟨hd,ht'⟩,_⟩ := cut_cover K ht
      exact ⟨d,hd,cut_switch_start hd ht' hs⟩

theorem cut_size (c : Cell P) (K : Finset P) :
    (c.cut K).card = (insert c.lo ((switches K).filter c.At)).card := by
  rw [← cut_starts]
  symm
  apply card_image_of_injOn
  intro d hd e he h
  exact (mem_cut.mp hd).unique (mem_cut.mp he) d.lo_at (h.symm ▸ e.lo_at)

theorem cut_bound (c : Cell P) (K : Finset P) : (c.cut K).card ≤ 2 * K.card + 1 := by
  rw [cut_size]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_filter_le _ _).trans (card_switches K)) _)

end Cell

#print axioms Cell.cut_cover
#print axioms Cell.cut_separated
#print axioms Cell.cut_lo
#print axioms Cell.cut_hi
#print axioms Cell.cut_status
#print axioms Cell.cut_disjoint
#print axioms Cell.cut_persistent
#print axioms Cell.cut_size
#print axioms Cell.cut_bound

end LevelProduct
