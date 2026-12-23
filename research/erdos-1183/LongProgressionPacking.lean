import LongProgressionGains

/-!
# Grouped packing at the displaced reference

The common shift is the progression start. The two individual shifts
are a persistent support value and a signed displacement of at most
the moving length. The latter is admissible in the local packing
theorem even when the translated windows extend beyond the parent.
A fixed constant 21172 is used for packing and for the elementary
window overlap. It is independent of the progression cutoff.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotRegular
open scoped Classical
noncomputable section
namespace LongProgression


def shape : Scale where
  K := 1
  positive := Nat.one_pos
  cutoff := 0
  C := 21172
  one := by norm_num

variable {H : Candidate} {I : Window} {A : ℤ → Prop} {θ : Params} {T : Finset ℤ}
    {B : MaskInduction.Cells H 1} {S : Finset ℕ} {R : Selection B S}
    {L : Family} {F G : Profile → ℝ} {P : Profile} {a : ℤ} {k d M : ℕ}
    {u : ℕ → Offer}

def groups (L : Family) (u : ℕ → Offer) (j : ℕ) :=
  L.ids.filter fun i => (u i).b = j

theorem group_data (h : R.Geometry L shape)
    (hs : R.SmallSpan L (fun i => (u i).b)) (j : ℕ) :
    PilotRegular.Cells.Data H.weight (groups L u j) R.cell j := by
  have hx (i : ℕ) (hi : i ∈ L.ids) :
      ∃ E : Finset H.carrier, E.card ≤ (u i).b ∧
        WeightedPoset.mass H.weight ((R.cell i).H \ E) ≤
          PilotRegular.Cells.len H.weight (R.cell i) ∧
        ∀ x ∈ (R.cell i).H, 2^(R.band i+1) ≤ H.weight x → x ∈ E := by
    apply (L.atId i).F.aside (h.factor i hi)
    intro hlt
    obtain ⟨h₁,h₂,h₃⟩ := hs i hi hlt
    rw [h.interval i hi] at h₃
    exact ⟨h₁,h₂,h₃⟩
  have hD : groups L u j ⊆ L.ids := filter_subset _ _
  apply PilotRegular.Cells.selection_data R (hD.trans h.selected) ?_
    (fun i hi => h.terminal i (hD hi)) (fun i hi => h.moves i (hD hi))
  · intro i hi
    obtain ⟨E,he,hm,_⟩ := hx i (hD hi)
    exact ⟨E,he.trans (mem_filter.mp hi).2.le,hm⟩
  right
  intro i hi t ht
  obtain ⟨hi,heq⟩ := mem_filter.mp hi
  obtain ⟨E,he,_,hm⟩ := hx i hi
  refine (card_le_card ?_).trans (he.trans heq.le)
  intro x hmem
  exact hm x (R.higher_subset (h.selected hi) ht hmem) (mem_filter.mp hmem).2

structure Prices (R : Selection B S) (L : Family) (u : ℕ → Offer)
    (θ : Params) (M : ℕ) (T : Finset ℤ) (a : ℤ) (k d : ℕ) : Prop where
  geo : R.Geometry L shape
  wins : ∀ i ∈ L.ids, Wins (u i) θ M (L.atId i).F T a k d
  span : R.SmallSpan L (fun i => (u i).b)
  shift : ∀ i ∈ L.ids, |(u i).η| ≤ (L.atId i).J.n
  step : ∀ i ∈ L.ids, ∀ j ∈ (L.atId i).slots, d ≤ ((L.atId i).W j).n

def moved (L : Family) (u : ℕ → Offer) (a : ℤ) (g : ℤ → ℝ) (i : ℕ) :=
  ((L.atId i).J.move ((u i).start a)).weight g

theorem Prices.group (h : Prices R L u θ M T a k d)
    (ha : H.Admissible I.l I.n A) (hg : RegularAt F G (r₀ θ) P) (j : ℕ) :
    (∑ i ∈ groups L u j, moved L u a (orbit G P) i) ≤
      price θ shape j * (I.move a).weight (orbit G P) := by
  obtain ⟨hl,hr⟩ := endpoints ha
  have he (i : ℕ) (hi : i ∈ groups L u j) :
      (u i).e ∈ LevelProduct.supportZ H.weight (R.cell i).H := by
    have hi' := (mem_filter.mp hi).1
    exact h.geo.support i hi' (h.wins i hi').point
  have hs (i : ℕ) (hi : i ∈ groups L u j) :
      |(u i).η| ≤ PilotRegular.Cells.len H.weight (R.cell i) := by
    have hi' := (mem_filter.mp hi).1
    have h₁ := h.shift i hi'
    rw [h.geo.interval i hi'] at h₁
    exact h₁
  have hu := (group_data h.geo h.span j).shifted hl hr
    (e := fun i => (u i).e) he (Nat.cast_pos.mp (r₀_pos θ)) hg a (fun i => (u i).η) hs
  apply le_trans _ hu
  apply sum_le_sum
  intro i hi
  simp only [moved,h.geo.interval i (mem_filter.mp hi).1,
    Offer.start,Window.move_move]
  rw [add_comm a (u i).e]

theorem Prices.sum (h : Prices R L u θ M T a k d)
    (ha : H.Admissible I.l I.n A) (hg : RegularAt F G (r₀ θ) P) :
    (∑ i ∈ L.ids, decay (rate θ) (u i).b * moved L u a (orbit G P) i) ≤
      series (rate θ - packRate θ) * shape.C * (I.move a).weight (orbit G P) := by
  have hn := Window.weight_nonneg hg.one_le (I.move a)
  apply sum_groups (c := shape) _ (fun i => (u i).b) _ (rate_gap θ) hn
  intro j
  refine (h.group ha hg j).trans (mul_le_mul_of_nonneg_right ?_ hn)
  exact le_mul_of_one_le_left (price_nonneg _ _ _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

#print axioms group_data
#print axioms Prices.group
#print axioms Prices.sum
end LongProgression
