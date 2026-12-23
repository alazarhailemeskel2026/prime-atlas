import WeightedDeletionBase
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Carrier penalties on chains of ideals

This file defines the penalty from Section 5 for a carrier of integer
ranks. The coefficient for missing ordinary levels is an arbitrary real
number. The lower estimate requires this coefficient to be at least one.
No regularity of the spacings in the carrier is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset
open scoped Classical

/-- Zero-based location, extended to all integers by counting earlier sites. -/
def index (A : Finset ℤ) (z : ℤ) : ℕ := (A.filter (· < z)).card

theorem index_mono (A : Finset ℤ) : Monotone (index A) := by
  intro y z h
  exact card_le_card (fun _ hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1, lt_of_lt_of_le (mem_filter.mp hx).2 h⟩)

theorem index_strict {A : Finset ℤ} {y z : ℤ} (hy : y ∈ A) (hlt : y < z) :
    index A y < index A z := by
  apply card_lt_card
  exact ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_trans (mem_filter.mp hx).2 hlt⟩,
    fun h => (lt_irrefl y) (mem_filter.mp (h (mem_filter.mpr ⟨hy, hlt⟩))).2⟩

theorem index_lt {A : Finset ℤ} {z : ℤ} (hz : z ∈ A) : index A z < A.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun h => (lt_irrefl z) (mem_filter.mp (h hz)).2⟩

variable {α β P : Type}

/-- Length of the range of cuts between the first and last values on C. -/
def cuts (f : α → ℕ) (C : Finset α) : ℕ :=
  C.sup fun x => C.sup fun y => f y - f x

theorem le_cuts {f : α → ℕ} {C : Finset α} {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    f y - f x ≤ cuts f C :=
  (le_sup (f := fun z => f z - f x) hy).trans
    (le_sup (f := fun t => C.sup fun z => f z - f t) hx)

theorem cuts_le {f : α → ℕ} {C : Finset α} {b : ℕ} :
    cuts f C ≤ b ↔ ∀ x ∈ C, ∀ y ∈ C, f y - f x ≤ b := by
  simp only [cuts, Finset.sup_le_iff]

theorem cuts_eq {f : α → ℕ} {C : Finset α} {l r : α}
    (hl : l ∈ C) (hr : r ∈ C)
    (hb : ∀ x ∈ C, f l ≤ f x ∧ f x ≤ f r) :
    cuts f C = f r - f l := by
  refine le_antisymm (cuts_le.mpr ?_) (le_cuts hl hr)
  intro x hx y hy
  have h₁ := (hb y hy).2
  have h₂ := (hb x hx).1
  omega

@[simp] theorem cuts_singleton (f : α → ℕ) (x : α) :
    cuts f {x} = 0 := by simp [cuts]

theorem cuts_map_le {f : α → ℕ} {g : β → ℕ} {C : Finset α} {D : Finset β}
    (e : β → α) (hd : ∀ y ∈ D, e y ∈ C) (he : ∀ y ∈ D, g y = f (e y)) :
    cuts g D ≤ cuts f C := by
  refine cuts_le.mpr ?_
  intro x hx y hy
  rw [he _ hx, he _ hy]
  exact le_cuts (hd _ hx) (hd _ hy)

variable [PartialOrder P] [Fintype P] {C : Finset (Finset P)} {I K : Finset P}

theorem ordered (hc : Nested C) (hi : I ∈ C) (hk : K ∈ C) (hle : I.card ≤ K.card) :
    I ⊆ K := by
  rcases hc.2 _ hi _ hk with h | h
  · exact h
  · rw [eq_of_subset_of_card_le h hle]

theorem card_inj (hc : Nested C) : Set.InjOn Finset.card (C : Set (Finset P)) :=
  fun _ hi _ hk e => eq_of_subset_of_card_le (ordered hc hi hk e.le) e.ge

theorem chain_card_le (hc : Nested C) : C.card ≤ Fintype.card P + 1 := by
  have h : C.image Finset.card ⊆ range (Fintype.card P + 1) := by
    intro n hn
    obtain ⟨I, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le I.card_le_univ)
  simpa only [card_image_of_injOn (card_inj hc), card_range] using card_le_card h

theorem chain_endpoints (hc : Nested C) (hne : C.Nonempty) :
    ∃ L ∈ C, ∃ R ∈ C, ∀ I ∈ C, L ⊆ I ∧ I ⊆ R := by
  obtain ⟨L, hl, hm⟩ := C.exists_min_image Finset.card hne
  obtain ⟨R, hr, hx⟩ := C.exists_max_image Finset.card hne
  exact ⟨L, hl, R, hr, fun I hi =>
    ⟨ordered hc hl hi (hm I hi), ordered hc hi hr (hx I hi)⟩⟩

/-- The carrier index of a shifted ideal weight. -/
def loc (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (I : Finset P) :=
  index A (rank s a I)

def Fits (A : Finset ℤ) (s : ℤ) (a : P → ℕ) : Prop :=
  ∀ I ∈ ideals P, rank s a I ∈ A

omit [PartialOrder P] [Fintype P] in
theorem loc_mono (A : Finset ℤ) (s : ℤ) (a : P → ℕ) {I J : Finset P} (h : I ⊆ J) :
    loc A s a I ≤ loc A s a J := by
  have hm := mass_mono a h
  exact index_mono A (by unfold rank; omega)

theorem loc_strict {A : Finset ℤ} {s : ℤ} {a : P → ℕ}
    (ha : ∀ x, 0 < a x) (hf : Fits A s a) (hi : I ∈ ideals P) (hik : I ⊂ K) :
    loc A s a I < loc A s a K := by
  have hm := mass_strict a ha hik
  exact index_strict (hf _ hi) (by unfold rank; omega)

theorem card_le_cuts {A : Finset ℤ} {s : ℤ} {a : P → ℕ}
    (ha : ∀ x, 0 < a x) (hf : Fits A s a) (hc : Nested C) (hne : C.Nonempty) :
    C.card ≤ cuts (loc A s a) C + 1 := by
  let f := loc A s a
  have hj : Set.InjOn f (C : Set (Finset P)) := by
    intro I hi K hk e
    by_contra h
    rcases hc.2 _ hi _ hk with h₁ | h₂
    · exact (loc_strict ha hf (hc.1 hi)
        (show I ⊂ K from ⟨h₁, fun h₂ => h (Subset.antisymm h₁ h₂)⟩)).ne e
    · exact (loc_strict ha hf (hc.1 hk)
        (show K ⊂ I from ⟨h₂, fun h₁ => h (Subset.antisymm h₁ h₂)⟩)).ne e.symm
  obtain ⟨L, hl, R, hr, hb⟩ := chain_endpoints hc hne
  have h : C.image f ⊆ Icc (f L) (f R) := by
    intro y hy
    obtain ⟨I, hi, rfl⟩ := mem_image.mp hy
    exact mem_Icc.mpr ⟨loc_mono _ _ _ (hb I hi).1, loc_mono _ _ _ (hb I hi).2⟩
  have hcount := card_le_card h
  rw [card_image_of_injOn hj, Nat.card_Icc] at hcount
  have hspan := le_cuts (f := f) hl hr
  change C.card ≤ cuts f C + 1
  omega

/-- Cost of one chain, with price θ per omitted ordinary level. -/
def cost (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (θ : ℝ) (C : Finset (Finset P)) : ℝ :=
  (cuts (loc A s a) C : ℝ) + θ * ((Fintype.card P + 1 - C.card : ℕ) : ℝ)

def chains (P : Type) [PartialOrder P] [Fintype P] :=
  (ideals P).powerset.filter fun C => Nested C ∧ C.Nonempty

theorem mem_chains : C ∈ chains P ↔ Nested C ∧ C.Nonempty := by
  rw [chains, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem chains_nonempty (P : Type) [PartialOrder P] [Fintype P] :
    (chains P).Nonempty := by
  obtain ⟨C, h⟩ := maximal_exists P
  exact ⟨C, mem_chains.mpr ⟨h.1, ∅, h.bottom⟩⟩

/-- G with a general coefficient θ. The section takes θ = n^τ. -/
def penalty (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (θ : ℝ) : ℝ :=
  ((chains P).image (cost A s a θ)).min' ((chains_nonempty P).image _)

theorem penalty_le (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (θ : ℝ)
    (hc : Nested C) (hne : C.Nonempty) :
    penalty A s a θ ≤ cost A s a θ C :=
  min'_le _ _ (mem_image_of_mem _ (mem_chains.mpr ⟨hc, hne⟩))

theorem minimizer (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (θ : ℝ) :
    ∃ C, Nested C ∧ C.Nonempty ∧ penalty A s a θ = cost A s a θ C := by
  have h : penalty A s a θ ∈ (chains P).image (cost A s a θ) := min'_mem _ _
  obtain ⟨C, hc, he⟩ := mem_image.mp h
  exact ⟨C, (mem_chains.mp hc).1, (mem_chains.mp hc).2, he.symm⟩

omit [PartialOrder P] in
theorem cost_nonneg (A : Finset ℤ) (s : ℤ) (a : P → ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (C : Finset (Finset P)) :
    0 ≤ cost A s a θ C :=
  add_nonneg (Nat.cast_nonneg _) (mul_nonneg hθ (Nat.cast_nonneg _))

theorem penalty_nonneg (A : Finset ℤ) (s : ℤ) (a : P → ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ penalty A s a θ := by
  obtain ⟨C, _, _, he⟩ := minimizer A s a θ
  rw [he]
  exact cost_nonneg _ _ _ hθ _

theorem penalty_lower {A : Finset ℤ} {s : ℤ} {a : P → ℕ}
    (ha : ∀ x, 0 < a x) (hf : Fits A s a) {θ : ℝ} (hθ : 1 ≤ θ) :
    (Fintype.card P : ℝ) ≤ penalty A s a θ := by
  obtain ⟨C, hc, hn, he⟩ := minimizer A s a θ
  rw [he, cost]
  let e := Fintype.card P + 1 - C.card
  have hk : Fintype.card P ≤ cuts (loc A s a) C + e := by
    have := card_le_cuts ha hf hc hn
    unfold e
    omega
  have h := Nat.cast_le (α := ℝ) |>.mpr hk
  rw [Nat.cast_add] at h
  exact h.trans (add_le_add le_rfl (le_mul_of_one_le_left (Nat.cast_nonneg _) hθ))

theorem penalty_upper {A : Finset ℤ} {s : ℤ} {a : P → ℕ} (hf : Fits A s a)
    (θ : ℝ) : penalty A s a θ ≤ ((A.card - 1 : ℕ) : ℝ) := by
  obtain ⟨C, hc⟩ := maximal_exists P
  have hu : cuts (loc A s a) C ≤ A.card - 1 := by
    refine cuts_le.mpr ?_
    intro I _ K hk
    have h : loc A s a K < A.card := index_lt (hf _ (hc.1.1 hk))
    omega
  refine (penalty_le _ _ _ _ hc.1 ⟨_, hc.bottom⟩).trans ?_
  rw [cost, hc.size, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  exact Nat.cast_le.mpr hu

#print axioms card_le_cuts
#print axioms minimizer
#print axioms penalty_lower
#print axioms penalty_upper
end SparsePenalty
