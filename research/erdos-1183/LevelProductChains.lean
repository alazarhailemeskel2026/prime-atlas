import LevelProductEmbedding

/-!
# Products of chains in the ideal lattice

Fill in the convex interval spanned by each nonempty chain. Cross
incomparability persists across the enlarged intervals. For each chain
we take the empty ideal and its principal initial segments in this
interval. All choices combine with one fixed included ideal, giving
an order embedding and the additive support formula with a common
shift and total span at most the mass of the ambient poset.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

namespace Chains

variable {P : Type} [Fintype P] [PartialOrder P] {C D I K : Finset P} {x y : P}

def Chain (C : Finset P) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

def bracket (C : Finset P) : Finset P :=
  univ.filter (fun x => ∃ y ∈ C, ∃ z ∈ C, y ≤ x ∧ x ≤ z)

def segment (C : Finset P) (x : P) : Finset P := (bracket C).filter (fun y => y ≤ x)

def choices (C : Finset P) : Finset (Finset P) := insert ∅ (C.image (segment C))

def weights (a : P → ℕ) (C : Finset P) := (choices C).image (mass a)

theorem mem_bracket : x ∈ bracket C ↔ ∃ y ∈ C, ∃ z ∈ C, y ≤ x ∧ x ≤ z := by
  simp [bracket]

theorem mem_segment : y ∈ segment C x ↔ y ∈ bracket C ∧ y ≤ x := mem_filter

theorem own_segment (hx : x ∈ C) : x ∈ segment C x :=
  mem_segment.mpr ⟨mem_bracket.mpr ⟨x,hx,x,hx,le_rfl,le_rfl⟩,le_rfl⟩

theorem bracket_convex (C : Finset P) : OrderConvex (bracket C) := by
  intro x y z hx hz hxy hyz
  obtain ⟨u,hu,_,_,hux,_⟩ := mem_bracket.mp hx
  obtain ⟨_,_,v,hv,_,hzv⟩ := mem_bracket.mp hz
  exact mem_bracket.mpr ⟨u,hu,v,hv,hux.trans hxy,hyz.trans hzv⟩

theorem bracket_parallel (h : Parallel C D) : Parallel (bracket C) (bracket D) := by
  intro x hx y hy
  obtain ⟨u,hu,v,hv,hux,hxv⟩ := mem_bracket.mp hx
  obtain ⟨w,hw,z,hz,hwy,hyz⟩ := mem_bracket.mp hy
  exact ⟨fun hxy => (h hu hz).1 (hux.trans (hxy.trans hyz)),
    fun hyx => (h hv hw).2 (hwy.trans (hyx.trans hxv))⟩

theorem choice_local (hi : I ∈ choices C) : I ∈ localIdeals (bracket C) := by
  apply mem_local.mpr
  rcases mem_insert.mp hi with rfl | hi
  · exact ⟨empty_subset _, fun _ _ _ h _ => (notMem_empty _ h).elim⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact ⟨filter_subset _ _,fun _ _ hx hy hxy =>
    mem_segment.mpr ⟨hx,hxy.trans (mem_segment.mp hy).2⟩⟩

theorem segment_mono (C : Finset P) (h : x ≤ y) : segment C x ⊆ segment C y :=
  fun _ hz => mem_segment.mpr ⟨(mem_segment.mp hz).1,(mem_segment.mp hz).2.trans h⟩

theorem comparable (hc : Chain C) (hi : I ∈ choices C) (hk : K ∈ choices C) :
    I ⊆ K ∨ K ⊆ I := by
  rcases mem_insert.mp hi with rfl | hi
  · exact .inl (empty_subset _)
  rcases mem_insert.mp hk with rfl | hk
  · exact .inr (empty_subset _)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
  exact (hc _ hx _ hy).imp (segment_mono _) (segment_mono _)

theorem choices_card (C : Finset P) : (choices C).card = C.card + 1 := by
  have hn : ∅ ∉ C.image (segment C) := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact notMem_empty _ (he ▸ own_segment hx)
  have hinj : Set.InjOn (segment C) (C : Set P) := by
    intro x hx y hy he
    have hs := own_segment (show x ∈ C from hx)
    have ht := own_segment (show y ∈ C from hy)
    rw [he] at hs
    rw [← he] at ht
    exact le_antisymm (mem_segment.mp hs).2 (mem_segment.mp ht).2
  rw [choices,card_insert_of_notMem hn,card_image_of_injOn hinj]

theorem full_choice (hc : Chain C) (hn : C.Nonempty) : bracket C ∈ choices C := by
  obtain ⟨x,hx,hmax⟩ := C.exists_maximal hn
  have he : segment C x = bracket C := by
    apply Subset.antisymm (filter_subset _ _)
    intro y hy
    obtain ⟨_,_,z,hz,_,hyz⟩ := mem_bracket.mp hy
    have hz' := (hc z hz x hx).elim id (hmax hz)
    exact mem_segment.mpr ⟨hy,hyz.trans hz'⟩
  exact mem_insert.mpr (.inr (mem_image.mpr ⟨x,hx,he⟩))

theorem weights_spec (a : P → ℕ) (ha : ∀ x, 0 < a x) (hc : Chain C) (hn : C.Nonempty) :
    0 ∈ weights a C ∧ (weights a C).card = C.card + 1 ∧
    (weights a C).sup id = mass a (bracket C) := by
  have hinj : Set.InjOn (mass a) (choices C : Set (Finset P)) := by
    intro I hi K hk he
    rcases comparable hc hi hk with h | h
    · exact Subset.antisymm h (Classical.byContradiction (fun hn =>
        (mass_strict a ha ⟨h,hn⟩).ne he))
    · exact Subset.antisymm (Classical.byContradiction (fun hn =>
        (mass_strict a ha ⟨h,hn⟩).ne he.symm)) h
  refine ⟨mem_image.mpr ⟨∅,mem_insert_self _ _,by simp [mass]⟩,
    (card_image_of_injOn hinj).trans (choices_card C),?_⟩
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro n h
    obtain ⟨I,hi,rfl⟩ := mem_image.mp h
    exact mass_mono a (mem_local.mp (choice_local hi)).1
  · exact le_sup (f := id) (mem_image_of_mem (mass a) (full_choice hc hn))

variable {ι : Type} [Fintype ι] {G : ι → Finset P}

structure System (G : ι → Finset P) : Prop where
  nonempty : ∀ i, (G i).Nonempty
  chain : ∀ i, Chain (G i)
  apart : ∀ i j, i ≠ j → Parallel (G i) (G j)

def total (G : ι → Finset P) : Finset P := univ.biUnion (fun i => bracket (G i))

abbrev State (G : ι → Finset P) := ∀ i, ↥(choices (G i))

def select (G : ι → Finset P) (f : State G) : Finset P :=
  univ.biUnion (fun i => (f i).val)

def place (G : ι → Finset P) (f : State G) : Finset P :=
  Pre univ (total G) ∪ select G f

theorem mem_total : x ∈ total G ↔ ∃ i, x ∈ bracket (G i) := by simp [total]

theorem mem_select {f : State G} : x ∈ select G f ↔ ∃ i, x ∈ (f i).val := by simp [select]

omit [Fintype ι] in
theorem choice_sub (f : State G) (i : ι) : (f i).val ⊆ bracket (G i) :=
  (mem_local.mp (choice_local (f i).property)).1

theorem select_sub (f : State G) : select G f ⊆ total G := by
  intro y hy
  obtain ⟨i,hi⟩ := mem_select.mp hy
  exact mem_total.mpr ⟨i,choice_sub f i hi⟩

namespace System
variable (h : System G)
include h

omit [Fintype ι] in
theorem same_index {i j : ι} (hx : x ∈ bracket (G i)) (hy : y ∈ bracket (G j))
    (hxy : x ≤ y) : i = j := by
  by_contra hn
  exact (bracket_parallel (h.apart i j hn) hx hy).1 hxy

theorem total_convex : OrderConvex (total G) := by
  intro x y z hx hz hxy hyz
  obtain ⟨i,hi⟩ := mem_total.mp hx
  obtain ⟨j,hj⟩ := mem_total.mp hz
  have hij := h.same_index hi hj (hxy.trans hyz)
  subst j
  exact mem_total.mpr ⟨i,bracket_convex _ hi hj hxy hyz⟩

theorem select_local (f : State G) : select G f ∈ localIdeals (total G) := by
  refine mem_local.mpr ⟨select_sub f,?_⟩
  intro p q hp hq hpq
  obtain ⟨i,hi⟩ := mem_total.mp hp
  obtain ⟨j,hj⟩ := mem_select.mp hq
  have hij := h.same_index hi (choice_sub f j hj) hpq
  subst j
  exact mem_select.mpr ⟨i,(mem_local.mp (choice_local (f i).property)).2 hi hj hpq⟩

theorem place_ideal (f : State G) : place G f ∈ ideals P :=
  convex_choice h.total_convex (h.select_local f)

theorem place_at (f : State G) {i : ι} (hx : x ∈ bracket (G i)) :
    x ∈ place G f ↔ x ∈ (f i).val := by
  constructor
  · intro hm
    rcases mem_union.mp hm with hp | hs
    · exact ((mem_Pre.mp hp).2.1 (mem_total.mpr ⟨i,hx⟩)).elim
    obtain ⟨j,hj⟩ := mem_select.mp hs
    have hij := h.same_index hx (choice_sub f j hj) le_rfl
    subst j
    exact hj
  · exact fun hx' => mem_union_right _ (mem_select.mpr ⟨i,hx'⟩)

theorem place_le {f g : State G} : place G f ⊆ place G g ↔ f ≤ g := by
  constructor
  · intro hh i x hx
    have hx' := choice_sub f i hx
    exact (h.place_at g hx').mp (hh ((h.place_at f hx').mpr hx))
  · intro hh
    apply union_subset_union Subset.rfl
    intro x hx
    obtain ⟨i,hi⟩ := mem_select.mp hx
    exact mem_select.mpr ⟨i,hh i hi⟩

/-- Independent choices are embedded as an ordered product. -/
def embedding : State G ↪o ↥(ideals P) where
  toFun := fun f => ⟨place G f,h.place_ideal f⟩
  inj' := by
    intro f g he
    have e : place G f = place G g := congrArg Subtype.val he
    exact le_antisymm (h.place_le.mp (le_of_eq e)) (h.place_le.mp (ge_of_eq e))
  map_rel_iff' := by
    intro f g
    exact h.place_le

theorem place_rank (a : P → ℕ) (s : ℤ) (f : State G) :
    rank s a (place G f) =
      rank s a (Pre univ (total G)) + ((∑ i, mass a (f i).val : ℕ) : ℤ) := by
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => (f i).val) :=
    fun i _ j _ hn =>
      (bracket_parallel (h.apart i j hn)).disjoint.mono (choice_sub f i) (choice_sub f j)
  rw [place,convex_shift h.total_convex (h.select_local f)]
  unfold mass select
  rw [sum_biUnion hd]

theorem total_mass (a : P → ℕ) :
    (∑ i, mass a (bracket (G i))) = mass a (total G) := by
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => bracket (G i)) :=
    fun i _ j _ hn => (bracket_parallel (h.apart i j hn)).disjoint
  unfold mass total
  rw [sum_biUnion hd]

/-- The rank support of the embedded product equals the translated sumset. -/
theorem rank_iff (a : P → ℕ) (s z : ℤ) :
    (∃ f : State G, rank s a (h.embedding f).val = z) ↔
      ∃ t : ι → ℕ, (∀ i, t i ∈ weights a (G i)) ∧
        rank s a (Pre univ (total G)) + ((∑ i, t i : ℕ) : ℤ) = z := by
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨fun i => mass a (f i).val,?_,(h.place_rank a s f).symm⟩
    intro i
    exact mem_image.mpr ⟨_,(f i).property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have pick (i : ι) : ∃ I ∈ choices (G i), mass a I = t i := mem_image.mp (ht i)
    let f : State G := fun i => ⟨(pick i).choose,(pick i).choose_spec.1⟩
    have he (i : ι) : mass a (f i).val = t i := (pick i).choose_spec.2
    refine ⟨f,(h.place_rank a s f).trans ?_⟩
    simp_rw [he]

/-- The translated sumset is entirely present in the original rank support. -/
theorem products (a : P → ℕ) (ha : ∀ x, 0 < a x) (s : ℤ) :
    ∃ (v : ℤ) (T : ι → Finset ℕ),
      (∀ i, 0 ∈ T i ∧ (T i).card = (G i).card + 1) ∧
      (∑ i, (T i).sup id) ≤ mass a univ ∧
      ∀ t : ι → ℕ, (∀ i, t i ∈ T i) →
        v + ((∑ i, t i : ℕ) : ℤ) ∈ (ideals P).image (rank s a) := by
  have ht (i : ι) := weights_spec a ha (h.chain i) (h.nonempty i)
  refine ⟨rank s a (Pre univ (total G)),fun i => weights a (G i),
    fun i => ⟨(ht i).1,(ht i).2.1⟩,?_,?_⟩
  · calc
      _ = ∑ i, mass a (bracket (G i)) := sum_congr rfl (fun i _ => (ht i).2.2)
      _ ≤ _ := (h.total_mass a).le.trans (mass_mono a (subset_univ _))
  · intro t hm
    obtain ⟨f,hf⟩ := (h.rank_iff a s _).mpr ⟨t,hm,rfl⟩
    exact mem_image.mpr ⟨_,(h.embedding f).property,hf⟩

end System
end Chains

#print axioms Chains.choices_card
#print axioms Chains.weights_spec
#print axioms Chains.System.embedding
#print axioms Chains.System.place_rank
#print axioms Chains.System.rank_iff
#print axioms Chains.System.products

end LevelProduct
