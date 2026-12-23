import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Tauto

/-!
# From finite rank prefixes to arbitrary two-colorings

This file proves the reduction independently of the numerical certificate.
The hypothesis `PrefixBound m x y` concerns only the first m+1 colors of each
binary word.  It supplies two closed families on a positive prefix of span l
whose sizes satisfy x*l + y ≤ y*(r+b).  The conclusion concerns every
coloring of the Boolean lattice on n points, with no dependence on rank.

The rank reduction and shared-endpoint argument follow A. Uyar, Rank Words
and a Lower Bound for Monochromatic Sublattices (2026), Section 2.
This independent implementation includes finite Ramsey thinning and the
mathematical rules for recipes, joins, products, and binary branching.
The finite certificate is an explicit hypothesis, never an axiom.
-/

set_option autoImplicit false

namespace Erdos1183
open Finset
variable {α : Type}

/-- A single rank has a prescribed color inside a ground set. -/
def Hom (c : Finset α → Bool) (k : ℕ) (Y : Finset α) (b : Bool) : Prop :=
  ∀ S ⊆ Y, S.card = k → c S = b

theorem Hom.shrink {c : Finset α → Bool} {k : ℕ} {Y Z : Finset α} {b : Bool}
    (h : Hom c k Y b) (hZY : Z ⊆ Y) : Hom c k Z b :=
  fun S hS hcard => h S (hS.trans hZY) hcard

variable [DecidableEq α]

/-- Adding a distinguished point to the matching homogeneous class. -/
theorem Hom.extend {c : Finset α → Bool} {k : ℕ} {R : Finset α}
    {b : Bool} {a : α} (hR : Hom c (k+1) R b)
    (ha : Hom (fun S => c (insert a S)) k R b) :
    Hom c (k+1) (insert a R) b := by
  intro S hS hs
  by_cases h : a ∈ S
  · have hl : S.erase a ⊆ R := by
      intro i hi
      exact (mem_insert.mp (hS (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    have hc : (S.erase a).card = k := by rw [card_erase_of_mem h, hs, Nat.add_sub_cancel]
    simpa only [insert_erase h] using ha _ hl hc
  · apply hR _ _ hs
    intro i hi
    exact (mem_insert.mp (hS hi)).resolve_left (fun e => h (e ▸ hi))

/-- Existence of a threshold, uniform over arbitrary finite ground sets. -/
def RankThreshold (k : ℕ) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ {β : Type} [DecidableEq β] (V : Finset β)
    (c : Finset β → Bool), N ≤ V.card →
    ∃ Y ⊆ V, m ≤ Y.card ∧ ∃ b, Hom c k Y b

/-- For the inductive Ramsey step, separate the points selected so far by
    the colors they force on all extensions through later points. -/
theorem splitThreshold {k : ℕ} (hk : RankThreshold k) (t : ℕ) :
    ∃ N : ℕ, ∀ {β : Type} [DecidableEq β] (V : Finset β)
      (c : Finset β → Bool), N ≤ V.card →
      ∃ R ⊆ V, ∃ B ⊆ V, R.card + B.card = t ∧
        Hom c (k+1) R true ∧ Hom c (k+1) B false := by
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    intro β _ V c _
    refine ⟨∅, empty_subset _, ∅, empty_subset _, by simp, ?_, ?_⟩
    all_goals
      intro S hS hcard
      have hd := card_le_card hS
      rw [card_empty, hcard] at hd
      omega
  | succ t ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨N, hN⟩ := hk m
    refine ⟨N+1, ?_⟩
    intro β _ V c hV
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < V.card by omega)
    have hav : N ≤ (V.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨Y, hY, hy, b, hb⟩ := hN _ (fun S => c (insert a S)) hav
    obtain ⟨R, hR, B, hB, ht, hr, hb'⟩ := hm Y c hy
    have hr' := (hR.trans hY).trans (erase_subset a V)
    have hb'' := (hB.trans hY).trans (erase_subset a V)
    cases b with
    | false =>
      have hn : a ∉ B := fun h => notMem_erase a V (hY (hB h))
      refine ⟨R, hr', insert a B, insert_subset ha hb'', ?_, hr,
        hb'.extend (hb.shrink hB)⟩
      rw [card_insert_of_notMem hn]; omega
    | true =>
      have hn : a ∉ R := fun h => notMem_erase a V (hY (hR h))
      refine ⟨insert a R, insert_subset ha hr', B, hb'', ?_,
        hr.extend (hb.shrink hR), hb'⟩
      rw [card_insert_of_notMem hn]; omega

theorem finiteRamsey (k : ℕ) : RankThreshold k := by
  induction k with
  | zero =>
    intro m
    refine ⟨m, ?_⟩
    intro β _ V c hV
    refine ⟨V, Subset.rfl, hV, c ∅, ?_⟩
    intro S _ hS
    rw [card_eq_zero.mp hS]
  | succ k ih =>
    intro m
    obtain ⟨N, hN⟩ := splitThreshold ih (2*m)
    refine ⟨N, ?_⟩
    intro β _ V c hV
    obtain ⟨R, hR, B, hB, ht, hr, hb⟩ := hN V c hV
    by_cases h : m ≤ R.card
    · exact ⟨R, hR, h, true, hr⟩
    · exact ⟨B, hB, by omega, false, hb⟩

/-- Thin successively for all subset sizes from zero through k. -/
theorem simultaneous (k m : ℕ) :
    ∃ N : ℕ, ∀ {β : Type} [DecidableEq β] (V : Finset β)
      (c : Finset β → Bool), N ≤ V.card →
      ∃ Y ⊆ V, m ≤ Y.card ∧ ∀ i ≤ k, ∃ b, Hom c i Y b := by
  induction k generalizing m with
  | zero =>
    refine ⟨m, ?_⟩
    intro β _ V c hV
    refine ⟨V, Subset.rfl, hV, ?_⟩
    intro i hi
    refine ⟨c ∅, ?_⟩
    intro S _ hS
    rw [card_eq_zero.mp (show S.card = 0 by omega)]
  | succ k ih =>
    obtain ⟨t, ht⟩ := finiteRamsey (k+1) m
    obtain ⟨N, hN⟩ := ih t
    refine ⟨N, ?_⟩
    intro β _ V c hV
    obtain ⟨W, hW, hw, H⟩ := hN V c hV
    obtain ⟨Y, hY, hy, b, hb⟩ := ht W c hw
    refine ⟨Y, hY.trans hW, hy, ?_⟩
    intro i hi
    by_cases h : i ≤ k
    · obtain ⟨a, ha⟩ := H i h
      exact ⟨a, ha.shrink hY⟩
    · rw [show i = k+1 by omega]
      exact ⟨b, hb⟩

/-- A family is a sublattice in the ambient Boolean lattice, with the empty
    family permitted here to account for an absent color. -/
def Closed (F : Finset (Finset α)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F ∧ S ∩ T ∈ F

/-- The only input needed from the certificate. A word is presented as an
    infinite sequence for convenience. Only entries 0,...,m are used. -/
def PrefixBound (m x y : ℕ) : Prop :=
  ∀ w : ℕ → Bool, ∃ l : ℕ, 0 < l ∧ l ≤ m ∧
    ∃ R B : Finset (Finset (Fin l)), Closed R ∧ Closed B ∧
      (∀ S ∈ R, w S.card = true) ∧ (∀ S ∈ B, w S.card = false) ∧
      x*l + y ≤ y*(R.card + B.card)

/-- A closed single-color family between two prescribed endpoints.
    Neither endpoint is required to belong. -/
def Band (c : Finset α → Bool) (b : Bool) (A Z : Finset α)
    (F : Finset (Finset α)) : Prop :=
  Closed F ∧ ∀ S ∈ F, A ⊆ S ∧ S ⊆ Z ∧ c S = b

theorem bandEmpty {c : Finset α → Bool} {b : Bool} {A Z : Finset α} :
    Band c b A Z ∅ := by simp [Band, Closed]

theorem bandPoint {c : Finset α → Bool} {b : Bool} {A Z : Finset α}
    (h : A ⊆ Z) (hb : c A = b) : Band c b A Z {A} := by
  simp [Band, Closed, h, hb]

theorem Band.append {c : Finset α → Bool} {b : Bool} {A Z D : Finset α}
    {F G : Finset (Finset α)} (hf : Band c b A Z F) (hg : Band c b Z D G)
    (ha : A ⊆ Z) (hz : Z ⊆ D) : Band c b A D (F ∪ G) := by
  constructor
  · intro S hS T hT
    rcases mem_union.mp hS with hs|hs <;> rcases mem_union.mp hT with ht|ht
    · exact ⟨subset_union_left (hf.1 _ hs _ ht).1, subset_union_left (hf.1 _ hs _ ht).2⟩
    · have hst := (hf.2 _ hs).2.1.trans (hg.2 _ ht).1
      rw [union_eq_right.mpr hst, inter_eq_left.mpr hst]
      exact ⟨hT, hS⟩
    · have hts := (hf.2 _ ht).2.1.trans (hg.2 _ hs).1
      rw [union_eq_left.mpr hts, inter_eq_right.mpr hts]
      exact ⟨hS, hT⟩
    · exact ⟨subset_union_right (hg.1 _ hs _ ht).1, subset_union_right (hg.1 _ hs _ ht).2⟩
  · intro S hS
    rcases mem_union.mp hS with hs|hs
    · obtain ⟨ha', hz', hc⟩ := hf.2 _ hs
      exact ⟨ha', hz'.trans hz, hc⟩
    · obtain ⟨hz', hd', hc⟩ := hg.2 _ hs
      exact ⟨ha.trans hz', hd', hc⟩

theorem Band.endpoint {c : Finset α → Bool} {b : Bool} {A Z D : Finset α}
    {F G : Finset (Finset α)} (hf : Band c b A Z F) (hg : Band c b Z D G) :
    F ∩ G ⊆ {Z} := by
  intro S h
  obtain ⟨hF,hG⟩ := mem_inter.mp h
  exact mem_singleton.mpr (Subset.antisymm (hf.2 _ hF).2.1 (hg.2 _ hG).1)

/-- Only the shared endpoint may occur twice, and it has just one color. -/
theorem pairedCard {c : Finset α → Bool} {A Z D : Finset α}
    {R B S T : Finset (Finset α)}
    (hr : Band c true A Z R) (hb : Band c false A Z B)
    (hs : Band c true Z D S) (ht : Band c false Z D T) :
    R.card + B.card + (S.card + T.card) ≤ (R ∪ S).card + (B ∪ T).card + 1 := by
  have hd : Disjoint (R ∩ S) (B ∩ T) := by
    apply disjoint_left.mpr
    intro U h1 h2
    have hr' := (hr.2 U (mem_inter.mp h1).1).2.2
    have hb' := (hb.2 U (mem_inter.mp h2).1).2.2
    simp [hr'] at hb'
  have h := card_le_card (union_subset (hr.endpoint hs) (hb.endpoint ht))
  rw [card_union_of_disjoint hd, card_singleton] at h
  have h1 := card_union_add_card_inter R S
  have h2 := card_union_add_card_inter B T
  omega

/-- Embed the fresh points and adjoin A to every member. -/
def shift {l : ℕ} (A : Finset α) (e : Fin l → α) (S : Finset (Fin l)) : Finset α :=
  A ∪ S.image e

theorem embed {l : ℕ} {A Y Z : Finset α} {c : Finset α → Bool} {b : Bool}
    {e : Fin l → α} {w : ℕ → Bool} {F : Finset (Finset (Fin l))}
    (he : Function.Injective e) (hem : ∀ j, e j ∈ Z)
    (hz : Z ⊆ Y) (hd : Disjoint A Y)
    (hw : ∀ i ≤ l, Hom (fun S => c (A ∪ S)) i Y (w i))
    (hf : Closed F) (hc : ∀ S ∈ F, w S.card = b) :
    Band c b A (A ∪ Z) (F.image (shift A e)) ∧
      (F.image (shift A e)).card = F.card := by
  have hs : ∀ S : Finset (Fin l), S.image e ⊆ Z := by
    intro S u hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    exact hem j
  have inv : ∀ S : Finset (Fin l), shift A e S \ A = S.image e := by
    intro S
    ext u
    have h : u ∈ S.image e → u ∉ A :=
      fun hu hua => disjoint_left.mp hd hua (hz (hs S hu))
    simp only [shift, mem_sdiff, mem_union]
    exact ⟨fun h' => h'.1.resolve_left h'.2, fun h' => ⟨Or.inr h', h h'⟩⟩
  have inj : Function.Injective (shift A e) := by
    intro S T h
    apply image_injective he
    rw [← inv S, ← inv T, h]
  refine ⟨⟨?_, ?_⟩, card_image_of_injective _ inj⟩
  · intro U hU V hV
    obtain ⟨S, hs', rfl⟩ := mem_image.mp hU
    obtain ⟨T, ht', rfl⟩ := mem_image.mp hV
    refine ⟨mem_image.mpr ⟨S ∪ T, (hf _ hs' _ ht').1, ?_⟩,
            mem_image.mpr ⟨S ∩ T, (hf _ hs' _ ht').2, ?_⟩⟩
    · simp only [shift, image_union, union_left_comm, union_assoc]
      rw [← union_assoc A A, union_idempotent]
    · simp only [shift, image_inter S T he, union_inter_distrib_left]
  · intro U hU
    obtain ⟨S, hs', rfl⟩ := mem_image.mp hU
    refine ⟨subset_union_left, union_subset_union Subset.rfl (hs S), ?_⟩
    have hl : S.card ≤ l := by simpa using card_le_univ S
    exact (hw S.card hl (S.image e) ((hs S).trans hz)
        (card_image_of_injective _ he)).trans (hc S hs')

/-- Uniform cost of obtaining one positive-span prefix at a given base. -/
def OneStep (x y N : ℕ) : Prop :=
  ∀ {β : Type} [DecidableEq β] (c : Finset β → Bool)
    (A D : Finset β), A ⊆ D → N ≤ (D \ A).card →
    ∃ Z : Finset β, A ⊆ Z ∧ Z ⊆ D ∧ A.card < Z.card ∧
      ∃ R B : Finset (Finset β), Band c true A Z R ∧ Band c false A Z B ∧
        x*(Z.card - A.card) + y ≤ y*(R.card + B.card)

theorem prefixStep {m x y : ℕ} (h : PrefixBound m x y) :
    ∃ N, OneStep x y N := by
  obtain ⟨N, hN⟩ := simultaneous m m
  refine ⟨N, ?_⟩
  intro β _ c A D had hcard
  obtain ⟨Y, hY, hy, H⟩ := hN (D \ A) (fun S => c (A ∪ S)) hcard
  have hh : ∀ i : ℕ, ∃ b, i ≤ m → Hom (fun S => c (A ∪ S)) i Y b := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨b, hb⟩ := H _ hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨false, fun h' => False.elim (hi h')⟩
  choose w hw using hh
  obtain ⟨l, hl, hlm, R, B, hr, hb, hr', hb', hsize⟩ := h w
  obtain ⟨Z, hz, heq⟩ := exists_subset_card_eq (hlm.trans hy)
  let e : Fin l → β := fun j => ((equivFinOfCardEq heq).symm j).val
  have he : Function.Injective e := by
    intro i j h'
    exact (equivFinOfCardEq heq).symm.injective (Subtype.ext h')
  have hem : ∀ j, e j ∈ Z := fun j => ((equivFinOfCardEq heq).symm j).property
  have hd : Disjoint A Y := disjoint_left.mpr
      (fun _ ha h' => (mem_sdiff.mp (hY h')).2 ha)
  have hw' : ∀ i ≤ l, Hom (fun S => c (A ∪ S)) i Y (w i) :=
    fun i hi => hw i (hi.trans hlm)
  obtain ⟨rr, rr'⟩ := embed he hem hz hd hw' hr hr'
  obtain ⟨bb, bb'⟩ := embed he hem hz hd hw' hb hb'
  have ha : (A ∪ Z).card = A.card + l := by
    rw [card_union_of_disjoint (Disjoint.mono_right hz hd), heq]
  have hzd : Z ⊆ D := fun _ h' => (mem_sdiff.mp (hY (hz h'))).1
  refine ⟨A ∪ Z, subset_union_left, union_subset had hzd, by omega,
          _, _, rr, bb, ?_⟩
  rwa [rr', bb', ha, Nat.add_sub_cancel_left]

/-- Repeated use of a prefix, with at most one point of double counting
    across the two colors at each concatenation. -/
theorem chain {x y N : ℕ} (h : OneStep x y N) (c : Finset α → Bool)
    (D : Finset α) (s : ℕ) (A : Finset α) (had : A ⊆ D) (hd : D.card - A.card = s) :
    ∃ R B : Finset (Finset α), Band c true A D R ∧ Band c false A D B ∧
      x*s + y ≤ y*(R.card + B.card) + x*N := by
  induction s using Nat.strong_induction_on generalizing A with
  | h s ih =>
    by_cases hbig : N ≤ s
    · have hleft : N ≤ (D \ A).card := by rwa [card_sdiff_of_subset had, hd]
      obtain ⟨Z, haz, hzd, hg, R, B, hr, hb, hsize⟩ := h c A D had hleft
      have hZ := card_le_card hzd
      have hlt : D.card - Z.card < s := by omega
      obtain ⟨S, T, hs, ht, ht'⟩ := ih _ hlt Z hzd rfl
      refine ⟨R ∪ S, B ∪ T, hr.append hs haz hzd, hb.append ht haz hzd, ?_⟩
      have hsum := Nat.mul_le_mul_left y (pairedCard hr hb hs ht)
      have heq : x*s = x*(Z.card - A.card) + x*(D.card - Z.card) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_add, Nat.mul_add y _ 1, Nat.mul_one] at hsum
      omega
    · have hle := Nat.mul_le_mul_left x (show s ≤ N by omega)
      cases hc : c A with
      | false =>
        refine ⟨∅, {A}, bandEmpty, bandPoint had hc, ?_⟩
        simp only [card_empty, card_singleton, zero_add, Nat.mul_one]
        omega
      | true =>
        refine ⟨{A}, ∅, bandPoint had hc, bandEmpty, ?_⟩
        simp only [card_empty, card_singleton, add_zero, Nat.mul_one]
        omega

/-- The paired lower bound includes the common endpoint of the entire chain. -/
theorem pairedTransfer {m x y : ℕ} (h : PrefixBound m x y) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ c : Finset (Fin n) → Bool,
      ∃ R B : Finset (Finset (Fin n)),
        Band c true ∅ univ R ∧ Band c false ∅ univ B ∧
        x*n + y ≤ y*(R.card + B.card) + x*N := by
  obtain ⟨N, hN⟩ := prefixStep h
  refine ⟨N, ?_⟩
  intro n c
  exact chain hN c univ n ∅ (empty_subset _) (by simp)

/-- The same conclusion as a nonempty monochromatic sublattice. -/
theorem transfer {m x y : ℕ} (h : PrefixBound m x y) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ c : Finset (Fin n) → Bool,
      ∃ b : Bool, ∃ F : Finset (Finset (Fin n)),
        F.Nonempty ∧ Closed F ∧ (∀ S ∈ F, c S = b) ∧
        x*n + y ≤ 2*y*F.card + x*N := by
  obtain ⟨N, hN⟩ := pairedTransfer h
  refine ⟨N, ?_⟩
  intro n c
  obtain ⟨R, B, hr, hb, hsize⟩ := hN n c
  have large : ∃ b F, Band c b ∅ univ F ∧ R.card + B.card ≤ 2*F.card := by
    by_cases h : R.card ≤ B.card
    · exact ⟨false, B, hb, by omega⟩
    · exact ⟨true, R, hr, by omega⟩
  obtain ⟨b, F, hf, hg⟩ := large
  have hle := Nat.mul_le_mul_left y hg
  rw [← Nat.mul_assoc, Nat.mul_comm y 2] at hle
  by_cases h : F.Nonempty
  · exact ⟨b, F, h, hf.1, fun S hs => (hf.2 S hs).2.2, by omega⟩
  · have hz : F.card = 0 := by
      by_contra h'
      apply h
      exact card_pos.mp (by omega)
    rw [hz, Nat.mul_zero] at hle
    refine ⟨c ∅, {∅}, singleton_nonempty _, ?_, ?_, ?_⟩
    · simp [Closed]
    · simp
    · omega

/-- k is guaranteed if every binary coloring has some nonempty monochromatic
    sublattice of size at least k. -/
def Guarantee (n k : ℕ) : Prop :=
  ∀ c : Finset (Fin n) → Bool, ∃ b : Bool, ∃ F : Finset (Finset (Fin n)),
    F.Nonempty ∧ Closed F ∧ (∀ S ∈ F, c S = b) ∧ k ≤ F.card

open scoped Classical in
noncomputable def scores (n : ℕ) : Finset ℕ :=
  (range (2^n+1)).filter (Guarantee n)

theorem mem_scores {n k : ℕ} : k ∈ scores n ↔ Guarantee n k := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    obtain ⟨_, F, _, _, _, hk⟩ := h (fun _ => false)
    have hf := card_le_univ F
    rw [Fintype.card_finset, Fintype.card_fin] at hf
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩

theorem scores_nonempty (n : ℕ) : (scores n).Nonempty := by
  refine ⟨0, mem_scores.mpr ?_⟩
  intro c
  exact ⟨c ∅, {∅}, singleton_nonempty _, by simp [Closed], by simp, Nat.zero_le _⟩

/-- The extremal function from the sublattice part of problem 1183. -/
noncomputable def f (n : ℕ) : ℕ := (scores n).max' (scores_nonempty n)

theorem guaranteed_iff {n k : ℕ} : Guarantee n k ↔ k ≤ f n := by
  constructor
  · intro hk
    exact le_max' _ _ (mem_scores.mpr hk)
  · intro hk c
    have h : Guarantee n (f n) := mem_scores.mp (max'_mem _ _)
    obtain ⟨b, F, hF, hC, hM, hL⟩ := h c
    exact ⟨b, F, hF, hC, hM, hk.trans hL⟩

/-- General transfer theorem. The loss x*N is independent of n. -/
theorem bound {m x y : ℕ} (h : PrefixBound m x y) :
    ∃ N : ℕ, ∀ n : ℕ, x*n + y ≤ 2*y*f n + x*N := by
  obtain ⟨N, hN⟩ := transfer h
  refine ⟨N, ?_⟩
  intro n
  by_contra hbad
  have hbetter : Guarantee n (f n + 1) := by
    intro c
    obtain ⟨b, F, hF, hC, hM, hL⟩ := hN n c
    refine ⟨b, F, hF, hC, hM, ?_⟩
    by_contra h'
    have hh := Nat.mul_le_mul_left (2*y) (show F.card ≤ f n by omega)
    omega
  have := guaranteed_iff.mp hbetter
  omega

/-- The transfer for a rate 13/10 prefix certificate on 121 ranks. -/
theorem thirteenTwentieths (h : PrefixBound 120 13 10) :
    ∃ C : ℕ, ∀ n : ℕ, 13*n ≤ 20*f n + C := by
  obtain ⟨N,hN⟩ := bound h
  exact ⟨13*N, fun n => by have := hN n; omega⟩

/-- A two-thirds transfer, conditional on any finite prefix certificate at rate 4/3. -/
theorem twoThirds {m : ℕ} (h : PrefixBound m 4 3) :
    ∃ C : ℕ, ∀ n : ℕ, 2*n ≤ 3*f n + C := by
  obtain ⟨N,hN⟩ := bound h
  exact ⟨2*N, fun n => by have := hN n; omega⟩

#print axioms Erdos1183.finiteRamsey
#print axioms Erdos1183.prefixStep
#print axioms Erdos1183.pairedTransfer
#print axioms Erdos1183.transfer
#print axioms Erdos1183.guaranteed_iff
#print axioms Erdos1183.bound
#print axioms Erdos1183.thirteenTwentieths
#print axioms Erdos1183.twoThirds

/-! ## The arithmetic construction rules used inside a certificate

A recipe has a span, a guaranteed size, and a predicate on permitted ranks.
The numerical certificate still has to supply the individual recipes and
cover all words. No trust in the computer search enters the next proofs.
-/

/-- Rules for reasoning solely about spans, lower bounds, and permitted ranks. -/
inductive Recipe : ℕ → ℕ → (ℕ → Prop) → Prop
  | point : Recipe 0 1 (fun i => i = 0)
  | edge (d : ℕ) (hd : 0 < d) : Recipe d 2 (fun i => i = 0 ∨ i = d)
  | join {a b r s : ℕ} {P Q : ℕ → Prop} :
      Recipe a r P → Recipe b s Q →
      Recipe (a+b) (r+s-1) (fun i => P i ∨ ∃ j, Q j ∧ i = a+j)
  | product {a b r s : ℕ} {P Q : ℕ → Prop} :
      Recipe a r P → Recipe b s Q →
      Recipe (a+b) (r*s) (fun i => ∃ j k, P j ∧ Q k ∧ i = j+k)
  | reverse {d r : ℕ} {P : ℕ → Prop} :
      Recipe d r P → Recipe d r (fun i => P (d-i))
  | weaken {d r t : ℕ} {P Q : ℕ → Prop} :
      Recipe d r P → t ≤ r → (∀ i ≤ d, P i → Q i) → Recipe d t Q

/-- Realization over any ground set with the right number of points. -/
def Realizable (d r : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ {β : Type} [DecidableEq β] (V : Finset β), V.card = d →
    ∃ F : Finset (Finset β), Closed F ∧ (∀ S ∈ F, S ⊆ V ∧ P S.card) ∧ r ≤ F.card

theorem splitGround {a b : ℕ} {V : Finset α} (hv : V.card = a+b) :
    ∃ A B : Finset α, A.card = a ∧ B.card = b ∧ Disjoint A B ∧ A ∪ B = V := by
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show a ≤ V.card by omega)
  refine ⟨A,V \ A,ha,?_,disjoint_sdiff,union_sdiff_of_subset hA⟩
  rw [card_sdiff_of_subset hA, hv, ha, Nat.add_sub_cancel_left]

theorem addBase {A B : Finset α} {F : Finset (Finset α)} {P : ℕ → Prop}
    (hAB : Disjoint A B) (hF : Closed F) (h : ∀ S ∈ F, S ⊆ B ∧ P S.card) :
    ∃ G : Finset (Finset α), Closed G ∧ G.card = F.card ∧
      ∀ S ∈ G, A ⊆ S ∧ S ⊆ A ∪ B ∧ ∃ j, P j ∧ S.card = A.card + j := by
  let lift : Finset α → Finset α := fun S => A ∪ S
  have inv : ∀ S ∈ F, lift S \ A = S := by
    intro S hs
    ext z
    have hz : z ∈ S → z ∉ A :=
      fun h' ha => disjoint_left.mp hAB ha ((h _ hs).1 h')
    simp only [lift, mem_sdiff, mem_union]
    exact ⟨fun h' => h'.1.resolve_left h'.2, fun h' => ⟨Or.inr h', hz h'⟩⟩
  have inj : Set.InjOn lift ↑F := by
    intro S hs T ht hst
    rw [← inv _ hs, ← inv _ ht, hst]
  refine ⟨F.image lift, ?_, card_image_of_injOn inj, ?_⟩
  · intro U hU V hV
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hU
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hV
    constructor
    · refine mem_image.mpr ⟨S ∪ T, (hF _ hs _ ht).1, ?_⟩
      simp only [lift, union_left_comm, union_assoc]
      rw [← union_assoc A A, union_idempotent]
    · exact mem_image.mpr ⟨S ∩ T, (hF _ hs _ ht).2, union_inter_distrib_left A S T⟩
  · intro U hU
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hU
    exact ⟨subset_union_left, union_subset_union Subset.rfl (h _ hs).1, S.card, (h _ hs).2,
      card_union_of_disjoint (hAB.mono_right (h _ hs).1)⟩

theorem Realizable.join {a b r s : ℕ} {P Q : ℕ → Prop}
    (h : Realizable a r P) (g : Realizable b s Q) :
    Realizable (a+b) (r+s-1) (fun i => P i ∨ ∃ j, Q j ∧ i = a+j) := by
  intro β _ V hv
  obtain ⟨A, B, ha, hb, hd, rfl⟩ := splitGround hv
  obtain ⟨R, hr, hr', hr''⟩ := h A ha
  obtain ⟨S, hs, hs', hs''⟩ := g B hb
  obtain ⟨T, ht, ht', ht''⟩ := addBase hd hs hs'
  have hR : Band (fun _ => true) true ∅ A R :=
    ⟨hr, fun U hu => ⟨empty_subset _, (hr' _ hu).1, rfl⟩⟩
  have hT : Band (fun _ => true) true A (A ∪ B) T :=
    ⟨ht, fun U hu => ⟨(ht'' _ hu).1, (ht'' _ hu).2.1, rfl⟩⟩
  have hab : A ⊆ A ∪ B := subset_union_left
  refine ⟨R ∪ T, (hR.append hT (empty_subset A) hab).1, ?_, ?_⟩
  · intro U hu
    rcases mem_union.mp hu with hU|hU
    · exact ⟨(hr' _ hU).1.trans hab, Or.inl (hr' _ hU).2⟩
    · obtain ⟨_, ht1, ht2⟩ := ht'' _ hU
      exact ⟨ht1, Or.inr (ha ▸ ht2)⟩
  · have hl := card_le_card (hR.endpoint hT)
    rw [card_singleton] at hl
    have hh := card_union_add_card_inter R T
    omega

theorem recoverLeft {S T A B : Finset α} (hs : S ⊆ A) (ht : T ⊆ B)
    (h : Disjoint A B) : (S ∪ T) ∩ A = S := by
  ext z
  simp only [mem_inter, mem_union]
  constructor
  · intro hz
    exact hz.1.resolve_right (fun x => disjoint_left.mp h hz.2 (ht x))
  · exact fun hz => ⟨Or.inl hz, hs hz⟩

theorem Realizable.product {a b r s : ℕ} {P Q : ℕ → Prop}
    (h : Realizable a r P) (g : Realizable b s Q) :
    Realizable (a+b) (r*s) (fun i => ∃ j k, P j ∧ Q k ∧ i = j+k) := by
  intro β _ V hv
  obtain ⟨A, B, ha, hb, hd, rfl⟩ := splitGround hv
  obtain ⟨R, hr, hr', hr''⟩ := h A ha
  obtain ⟨S, hs, hs', hs''⟩ := g B hb
  let p : Finset β × Finset β → Finset β := fun t => t.1 ∪ t.2
  have left : ∀ t ∈ R ×ˢ S, p t ∩ A = t.1 := by
    intro t ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    exact recoverLeft (hr' _ h1).1 (hs' _ h2).1 hd
  have right : ∀ t ∈ R ×ˢ S, p t ∩ B = t.2 := by
    intro t ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    dsimp [p]
    rw [union_comm]
    exact recoverLeft (hs' _ h2).1 (hr' _ h1).1 hd.symm
  have hinj : Set.InjOn p ↑(R ×ˢ S) := by
    intro t ht u hu he
    apply Prod.ext
    · rw [← left _ ht, ← left _ hu, he]
    · rw [← right _ ht, ← right _ hu, he]
  refine ⟨(R ×ˢ S).image p, ?_, ?_, ?_⟩
  · intro U hu V hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    obtain ⟨u, hU, rfl⟩ := mem_image.mp hv
    obtain ⟨ht1,ht2⟩ := mem_product.mp ht
    obtain ⟨hu1,hu2⟩ := mem_product.mp hU
    constructor
    · refine mem_image.mpr ⟨(t.1 ∪ u.1, t.2 ∪ u.2),
          mem_product.mpr ⟨(hr _ ht1 _ hu1).1, (hs _ ht2 _ hu2).1⟩, ?_⟩
      ext z
      simp only [p, mem_union]
      tauto
    · refine mem_image.mpr ⟨(t.1 ∩ u.1, t.2 ∩ u.2),
          mem_product.mpr ⟨(hr _ ht1 _ hu1).2, (hs _ ht2 _ hu2).2⟩, ?_⟩
      ext z
      have hl : z ∈ t.1 → z ∉ u.2 := fun h1 h2 =>
        disjoint_left.mp hd ((hr' _ ht1).1 h1) ((hs' _ hu2).1 h2)
      have hr0 : z ∈ u.1 → z ∉ t.2 := fun h1 h2 =>
        disjoint_left.mp hd ((hr' _ hu1).1 h1) ((hs' _ ht2).1 h2)
      simp only [p, mem_union, mem_inter]
      tauto
  · intro U hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    obtain ⟨hr1,hr2⟩ := hr' _ h1
    obtain ⟨hs1,hs2⟩ := hs' _ h2
    exact ⟨union_subset_union hr1 hs1, t.1.card, t.2.card, hr2, hs2,
      card_union_of_disjoint (Disjoint.mono hr1 hs1 hd)⟩
  · rw [card_image_of_injOn hinj, card_product]
    exact Nat.mul_le_mul hr'' hs''

theorem Realizable.reverse {d r : ℕ} {P : ℕ → Prop} (h : Realizable d r P) :
    Realizable d r (fun i => P (d-i)) := by
  intro β _ V hv
  obtain ⟨R, hr, hr', hr''⟩ := h V hv
  let f : Finset β → Finset β := fun S => V \ S
  have inv : ∀ S ∈ R, f (f S) = S := by
    intro S hs
    ext z
    have hz : z ∈ S → z ∈ V := fun h' => (hr' _ hs).1 h'
    simp only [f, mem_sdiff]
    tauto
  have hinj : Set.InjOn f ↑R := by
    intro S hs T ht he
    rw [← inv _ hs, ← inv _ ht, he]
  refine ⟨R.image f, ?_, ?_, ?_⟩
  · intro U hu W hw
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hw
    constructor
    · refine mem_image.mpr ⟨S ∩ T, (hr _ hs _ ht).2, ?_⟩
      ext z
      simp only [f, mem_sdiff, mem_inter, mem_union]
      tauto
    · refine mem_image.mpr ⟨S ∪ T, (hr _ hs _ ht).1, ?_⟩
      ext z
      simp only [f, mem_sdiff, mem_inter, mem_union]
      tauto
  · intro U hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    have hs' := (hr' _ hs).1
    refine ⟨sdiff_subset, ?_⟩
    have hh := card_le_card hs'
    have h1 : d - (f S).card = S.card := by
      dsimp [f]
      rw [card_sdiff_of_subset hs']
      omega
    change P (d - (f S).card)
    rw [h1]
    exact (hr' _ hs).2
  · rwa [card_image_of_injOn hinj]

/-- Every arithmetic recipe constructs a family of at least its stated size. -/
theorem Recipe.sound {d r : ℕ} {P : ℕ → Prop} (h : Recipe d r P) :
    Realizable d r P := by
  induction h with
  | point =>
    intro β _ V _
    refine ⟨{∅}, by simp [Closed], ?_, by simp⟩
    simp
  | edge d hd =>
    intro β _ V hv
    have hne : (∅ : Finset β) ≠ V := by
      intro h0
      rw [← h0, card_empty] at hv
      omega
    refine ⟨{∅, V}, ?_, ?_, (card_pair hne).ge⟩
    · intro U hu W hw
      simp only [mem_insert, mem_singleton] at hu hw
      rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> simp
    · intro U hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl|rfl <;> simp [hv]
  | join _ _ h1 h2 => exact h1.join h2
  | product _ _ h1 h2 => exact h1.product h2
  | reverse _ h1 => exact h1.reverse
  | weaken _ hl hw h1 =>
    intro β _ V hv
    obtain ⟨F,hF,hf,hcard⟩ := h1 V hv
    refine ⟨F,hF,?_,hl.trans hcard⟩
    intro S hs
    exact ⟨(hf _ hs).1, hw _ ((card_le_card (hf _ hs).1).trans hv.le) (hf _ hs).2⟩

/-- The progression factor is obtained from h disjoint blocks of size d. -/
theorem booleanFactor (h d : ℕ) (hd : 0 < d) :
    Recipe (h*d) (2^h) (fun i => ∃ j ≤ h, i = j*d) := by
  induction h with
  | zero =>
    rw [Nat.zero_mul, Nat.pow_zero]
    refine Recipe.weaken Recipe.point (Nat.le_refl _) ?_
    intro i _ hi
    exact ⟨0, le_rfl, by simpa using hi⟩
  | succ h ih =>
    rw [Nat.succ_mul, Nat.pow_succ]
    refine Recipe.weaken (ih.product (Recipe.edge d hd)) (Nat.le_refl _) ?_
    intro i _ h'
    obtain ⟨u,v,⟨j,hj,rfl⟩,hv,rfl⟩ := h'
    rcases hv with rfl|rfl
    · exact ⟨j, by omega, by simp⟩
    · exact ⟨j+1, by omega, (Nat.succ_mul j _).symm⟩

/-- A recipe can start later than rank zero and can end before l. -/
def Gives (w : ℕ → Bool) (l : ℕ) (b : Bool) (r : ℕ) : Prop :=
  r = 0 ∨ ∃ a d : ℕ, a+d ≤ l ∧ Recipe d r (fun i => w (a+i) = b)

theorem Gives.sound {w : ℕ → Bool} {l : ℕ} {b : Bool} {r : ℕ} (h : Gives w l b r) :
    ∃ F : Finset (Finset (Fin l)), Closed F ∧ (∀ S ∈ F, w S.card = b) ∧ r ≤ F.card := by
  rcases h with rfl|⟨a,d,had,t⟩
  · exact ⟨∅, by simp [Closed], by simp, by simp⟩
  obtain ⟨V,_,hv⟩ := exists_subset_card_eq
    (show a+d ≤ (univ : Finset (Fin l)).card by simpa using had)
  obtain ⟨A,B,ha,hb,hd,_⟩ := splitGround hv
  obtain ⟨F,hF,hf,hsize⟩ := t.sound B hb
  obtain ⟨G,hG,hcard,hg⟩ := addBase (P := fun i => w (a+i) = b) hd hF hf
  refine ⟨G,hG,?_,hsize.trans hcard.ge⟩
  intro S hs
  obtain ⟨_,_,j,hj,he⟩ := hg S hs
  rw [he,ha]
  exact hj

/-- A word closes once it has two permitted recipes meeting the target. -/
def Closes (w : ℕ → Bool) (m x y : ℕ) : Prop :=
  ∃ l : ℕ, 0 < l ∧ l ≤ m ∧ ∃ r s : ℕ,
    Gives w l true r ∧ Gives w l false s ∧ x*l + y ≤ y*(r+s)

/-- The numerical computation fixes red at rank zero. -/
def RecipeBound (m x y : ℕ) : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → Closes w m x y

theorem swapped {w : ℕ → Bool} {l r : ℕ} {b : Bool}
    (h : Gives (fun i => !(w i)) l b r) : Gives w l (!b) r := by
  rcases h with h|⟨a,d,hd,t⟩
  · exact Or.inl h
  refine Or.inr ⟨a,d,hd,t.weaken le_rfl ?_⟩
  intro i _ hi
  change (!(w (a+i))) = b at hi
  rw [← hi, Bool.not_not]

theorem RecipeBound.allWords {m x y : ℕ} (h : RecipeBound m x y) (w : ℕ → Bool) :
    Closes w m x y := by
  cases hw : w 0 with
  | true => exact h w hw
  | false =>
    obtain ⟨l,hl,hlm,r,s,hr,hs,ht⟩ := h (fun i => !(w i)) (by simp [hw])
    refine ⟨l,hl,hlm,s,r,swapped hs,swapped hr,?_⟩
    rwa [Nat.add_comm s r]

theorem RecipeBound.toPrefix {m x y : ℕ} (h : RecipeBound m x y) :
    PrefixBound m x y := by
  intro w
  obtain ⟨l,hl,hlm,r,s,hr,hs,ht⟩ := h.allWords w
  obtain ⟨R,hR,cR,lr⟩ := hr.sound
  obtain ⟨B,hB,cB,lb⟩ := hs.sound
  exact ⟨l,hl,hlm,R,B,hR,hB,cR,cB,ht.trans (Nat.mul_le_mul_left y (Nat.add_le_add lr lb))⟩

theorem recipeTransfer {m x y : ℕ} (h : RecipeBound m x y) :
    ∃ N : ℕ, ∀ n : ℕ, x*n + y ≤ 2*y*f n + x*N :=
  bound h.toPrefix

#print axioms Erdos1183.Recipe.sound
#print axioms Erdos1183.booleanFactor
#print axioms Erdos1183.RecipeBound.toPrefix
#print axioms Erdos1183.recipeTransfer

/-! ## Prefix-tree inference rules -/

/-- A product uses exactly the condition checked by intersecting shifted masks.
    P is a predicate on allowed distances from the latest rank. -/
theorem shiftedProduct {j v d h : ℕ} {P : ℕ → Prop} (hd : 0 < d)
    (t : Recipe j v (fun i => ∀ z ≤ h, P (i + z*d))) :
    Recipe (j+h*d) (v*2^h) P := by
  refine (t.product (booleanFactor h d hd)).weaken le_rfl ?_
  intro i _ hi
  obtain ⟨a,b,ha,⟨z,hz,rfl⟩,rfl⟩ := hi
  exact ha z hz

/-- A record ending at rank n in the specified color. -/
def Ends (w : ℕ → Bool) (b : Bool) (n q : ℕ) : Prop :=
  ∃ a d : ℕ, a+d = n ∧ Recipe d q (fun i => w (a+i) = b)

theorem Ends.start (w : ℕ → Bool) (n : ℕ) : Ends w (w n) n 1 := by
  refine ⟨n,0,rfl,Recipe.point.weaken le_rfl ?_⟩
  intro i _ hi
  simp [hi]

/-- The checker reads a suffix backwards and joins it to the earlier record. -/
theorem Ends.advance {w : ℕ → Bool} {b : Bool} {n q d t : ℕ}
    (old : Ends w b n q)
    (suffix : Recipe d t (fun i => w (n + d - i) = b)) :
    Ends w b (n+d) (q+t-1) := by
  obtain ⟨a,k,rfl,h⟩ := old
  refine ⟨a,k+d,by omega,(h.join suffix.reverse).weaken le_rfl ?_⟩
  intro i hi h'
  rcases h' with h1|⟨j,h2,h3⟩
  · exact h1
  · change w (a + k + d - (d-j)) = b at h2
    rw [show a + k + d - (d-j) = a + i by omega] at h2
    exact h2

theorem Ends.gives {w : ℕ → Bool} {b : Bool} {n q l : ℕ}
    (h : Ends w b n q) (hl : n ≤ l) : Gives w l b q := by
  obtain ⟨a,d,ha,h'⟩ := h
  exact Or.inr ⟨a,d,ha.le.trans hl,h'⟩

/-- Recipe labels depend on the word only up to the span of the prefix. -/
theorem Gives.agree {u w : ℕ → Bool} {l s : ℕ} {b : Bool}
    (h : Gives u l b s) (huw : ∀ i ≤ l, u i = w i) : Gives w l b s := by
  rcases h with h|⟨a,d,had,t⟩
  · exact Or.inl h
  refine Or.inr ⟨a,d,had,t.weaken le_rfl ?_⟩
  intro i hi h'
  rw [← huw (a+i) (by omega)]
  exact h'

/-- A finite tree closes a prefix immediately or closes both continuations.
    The depth d means that positions 0,...,d have already been fixed. -/
inductive Covered (m x y : ℕ) : (ℕ → Bool) → ℕ → Prop
  | leaf {w d} : d ≤ m → Closes w d x y → Covered m x y w d
  | branch {w : ℕ → Bool} {d : ℕ} : d < m →
      Covered m x y (Function.update w (d+1) false) (d+1) →
      Covered m x y (Function.update w (d+1) true) (d+1) →
      Covered m x y w d

theorem Covered.sound {m x y d : ℕ} {u : ℕ → Bool} (h : Covered m x y u d) :
    ∀ w : ℕ → Bool, (∀ i ≤ d, u i = w i) → Closes w m x y := by
  induction h with
  | leaf hd hc =>
    intro w hw
    obtain ⟨l,hl,hld,r,s,hR,hB,ht⟩ := hc
    exact ⟨l,hl,hld.trans hd,r,s,hR.agree (fun i hi => hw i (hi.trans hld)),
      hB.agree (fun i hi => hw i (hi.trans hld)),ht⟩
  | @branch u d _ _ _ ih0 ih1 =>
    intro w hw
    have he : ∀ i ≤ d+1, Function.update u (d+1) (w (d+1)) i = w i := by
      intro i hi
      by_cases hs : i = d+1
      · subst i; simp
      · rw [Function.update_of_ne hs]
        exact hw i (by omega)
    cases h' : w (d+1) with
    | false => rw [h'] at he; exact ih0 w he
    | true => rw [h'] at he; exact ih1 w he

theorem Covered.recipes {m x y : ℕ} (h : Covered m x y (fun _ => true) 0) :
    RecipeBound m x y := by
  intro w hw
  apply h.sound w
  intro i hi
  rw [show i = 0 by omega]
  exact hw.symm

/-- Transfer from a checked binary tree, still conditional on its existence. -/
theorem treeTransfer {m x y : ℕ} (h : Covered m x y (fun _ => true) 0) :
    ∃ N : ℕ, ∀ n : ℕ, x*n + y ≤ 2*y*f n + x*N :=
  recipeTransfer h.recipes

#print axioms Erdos1183.shiftedProduct
#print axioms Erdos1183.Ends.advance
#print axioms Erdos1183.treeTransfer

/-- A complete miniature certificate for two ranks, both continuations.
    It tests the root-color symmetry, the absent-color convention, and
    the branch rule independently of any external data. -/
theorem exampleTree : Covered 1 1 1 (fun _ => true) 0 := by
  refine Covered.branch (by decide) ?_ ?_
  · refine Covered.leaf (by decide) ⟨1, by decide, le_rfl, 1, 1, ?_, ?_, by decide⟩
    · exact (Ends.start _ 0).gives (by decide)
    · exact (Ends.start _ 1).gives le_rfl
  · refine Covered.leaf (by decide) ⟨1, by decide, le_rfl, 2, 0, ?_, Or.inl rfl, by decide⟩
    refine Or.inr ⟨0,1,le_rfl,(Recipe.edge 1 (by decide)).weaken le_rfl ?_⟩
    intro i _ hi
    rcases hi with rfl|rfl <;> decide

#print axioms Erdos1183.exampleTree

end Erdos1183

