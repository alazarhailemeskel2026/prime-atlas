import ShortFactorHall
import LevelProductChains
import Mathlib.Data.Fintype.Sum

/-!
# Finite chain covers

A finite poset with every antichain of size at most w has a cover
by w chains. Empty chains are allowed. Match each point injectively
to a strictly smaller point or one of w labels. In a Hall test set
only its maximal elements need the labels. Following the matching
ends at some label, and all points reaching a common label form a
chain. The projection bound uses only this cover property.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset LevelProduct.Chains
open scoped Classical

variable {P : Type} [PartialOrder P] {w : ℕ}

/-- A chain indexed by each label and a covering property. -/
structure Cover (P : Type) [PartialOrder P] (w : ℕ) where
  C : Fin w → Finset P
  chain : ∀ i, Chain (C i)
  covers : ∀ x, ∃ i, x ∈ C i

/-- An upper bound on the ordinary width of the poset. -/
def AtMost (P : Type) [PartialOrder P] (w : ℕ) : Prop :=
  ∀ A : Finset P, (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.card ≤ w

/-- One matching step, either to a smaller point or to a label. -/
def allowed (x : P) (v : P ⊕ Fin w) : Prop :=
  ∀ y, v = Sum.inl y → y < x

private theorem hall_step [Fintype P] (hw : AtMost P w) (S : Finset P) :
    S.card ≤ (S.biUnion (fun x => (univ : Finset (P ⊕ Fin w)).filter (allowed x))).card := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  let A := S.filter (fun y => ¬ ∃ x ∈ S, y < x)
  have ha : A.card ≤ w := by
    apply hw
    intro x hx y hy h
    by_contra hn
    exact (mem_filter.mp hx).2 ⟨y,(mem_filter.mp hy).1,lt_of_le_of_ne h hn⟩
  let L := (S \ A).image (Sum.inl : P → P ⊕ Fin w)
  let R := univ.image (Sum.inr : Fin w → P ⊕ Fin w)
  have hdis : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro v hl hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hl
    obtain ⟨i,_,h⟩ := mem_image.mp hr
    cases h
  have hcard : S.card ≤ (L ∪ R).card := by
    rw [card_union_of_disjoint hdis]
    unfold L R
    rw [card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    have := card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset _ _)
    omega
  apply hcard.trans
  apply card_le_card
  intro v hv
  rcases mem_union.mp hv with hl | hr
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
    obtain ⟨hys,hya⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,hyx⟩ : ∃ x ∈ S, y < x :=
      Classical.byContradiction (fun h => hya (mem_filter.mpr ⟨hys,h⟩))
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,
      fun z he => (Sum.inl.inj he) ▸ hyx⟩⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨x,hx⟩ := hs
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,fun _ he => by cases he⟩⟩

private inductive Route (f : P → P ⊕ Fin w) (i : Fin w) : ℕ → P → Prop
  | stop {x : P} (h : f x = Sum.inr i) : Route f i 0 x
  | step {x y : P} {n : ℕ} (h : f x = Sum.inl y) (hr : Route f i n y) :
      Route f i (n+1) x

variable {f : P → P ⊕ Fin w}

private theorem route_exists [Fintype P] (hf : ∀ x, allowed x (f x)) (x : P) :
    ∃ i n, Route f i n x := by
  let S := univ.filter (fun y => ¬ ∃ i n, Route f i n y)
  by_contra h
  obtain ⟨y,hy,hmin⟩ := S.exists_minimal ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  apply (mem_filter.mp hy).2
  cases he : f y with
  | inr i => exact ⟨i,0,.stop he⟩
  | inl z =>
    have hz := hf y z he
    have hne : ∃ i n, Route f i n z := by
      by_contra hn
      exact hz.not_ge (hmin (mem_filter.mpr ⟨mem_univ _,hn⟩) hz.le)
    obtain ⟨i,n,hr⟩ := hne
    exact ⟨i,n+1,.step he hr⟩

omit [PartialOrder P] in
private theorem route_unique (hinj : Function.Injective f)
    {i n x y} (hx : Route f i n x) (hy : Route f i n y) : x = y := by
  induction hx generalizing y with
  | stop h =>
    cases hy with
    | stop h' => exact hinj (h.trans h'.symm)
  | step h hr ih =>
    cases hy with
    | step h' hr' =>
      apply hinj
      rw [h,h',ih hr']

private theorem route_le (hf : ∀ x, allowed x (f x)) (hinj : Function.Injective f)
    {i n m x y} (hx : Route f i n x) (hy : Route f i m y) (hle : n ≤ m) : x ≤ y := by
  induction hy generalizing x n with
  | stop h =>
    obtain rfl := Nat.eq_zero_of_le_zero hle
    exact (route_unique hinj hx (.stop h)).le
  | step h hr ih =>
    rcases Nat.eq_or_lt_of_le hle with h' | h'
    · subst n
      exact (route_unique hinj hx (.step h hr)).le
    · exact (ih hx (Nat.le_of_lt_succ h')).trans (hf _ _ h).le

/-- The finite chain-cover direction of Dilworth's theorem. -/
theorem chain_cover [Fintype P] (hw : AtMost P w) : Nonempty (Cover P w) := by
  rcases isEmpty_or_nonempty P with hp | hp
  · refine ⟨fun _ => ∅,?_,fun x => isEmptyElim x⟩
    intro i x hx
    exact False.elim (notMem_empty x hx)
  letI : Nonempty (P ⊕ Fin w) := ⟨Sum.inl (Classical.choice hp)⟩
  let F := fun x => (univ : Finset (P ⊕ Fin w)).filter (allowed x)
  obtain ⟨f,hf,hinj⟩ := matching (I := univ) F (fun S _ => hall_step hw S)
  have ha : ∀ x, allowed x (f x) := fun x => (mem_filter.mp (hf x (mem_univ _))).2
  have hi : Function.Injective f := fun _ _ h => hinj (mem_univ _) (mem_univ _) h
  let C := fun i => univ.filter (fun x => ∃ n, Route f i n x)
  refine ⟨C,?_,?_⟩
  · intro i x hx y hy
    obtain ⟨n,hx⟩ := (mem_filter.mp hx).2
    obtain ⟨m,hy⟩ := (mem_filter.mp hy).2
    exact (le_total n m).imp (route_le ha hi hx hy) (route_le ha hi hy hx)
  · intro x
    obtain ⟨i,n,h⟩ := route_exists ha x
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,n,h⟩⟩

#print axioms chain_cover
end ShortFactor
