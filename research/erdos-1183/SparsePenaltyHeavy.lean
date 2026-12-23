import SparsePenaltyEndpoints

/-!
# Heavy atoms and excluded levels

A level is excluded when the chosen chain misses it or a heavy atom
has a switch there. Heavy atoms include both endpoint active sets.
The estimates are finite and explicit for any positive charge threshold
and omitted-level coefficient. Cells that avoid all excluded levels
have full chain coverage and only light moving atoms.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]
variable {C : Finset (Finset P)} {L R H : Finset P} {c : Cell P}
variable {A : Finset ℤ} {s : ℤ} {a : P → ℕ} {θ δ : ℝ}

/-- Unrepresented levels of the original lattice. -/
def missing (C : Finset (Finset P)) := range (Fintype.card P + 1) \ C.image Finset.card

theorem missing_card (hc : Nested C) :
    (missing C).card = Fintype.card P + 1 - C.card := by
  have h : C.image Finset.card ⊆ range (Fintype.card P + 1) := by
    intro t ht
    obtain ⟨I, _, rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le I.card_le_univ)
  rw [missing, card_sdiff_of_subset h, card_range, card_image_of_injOn (card_inj hc)]

omit [PartialOrder P] in
theorem cuts_le_cost (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (C : Finset (Finset P))
    (hθ : 0 ≤ θ) : (cuts (loc A s a) C : ℝ) ≤ cost A s a θ C :=
  le_add_of_nonneg_right (mul_nonneg hθ (Nat.cast_nonneg _))

theorem missing_cost (hc : Nested C) (A : Finset ℤ) (s : ℤ) (a : P → ℕ)
    (hθ : 0 < θ) : ((missing C).card : ℝ) ≤ cost A s a θ C / θ := by
  rw [missing_card hc, le_div_iff₀ hθ, mul_comm]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Atoms with excessive charge. -/
def expensive (g : P → ℕ) (δ : ℝ) := univ.filter fun x => δ < (g x : ℝ)

/-- Also exclude the two active sets at the endpoints. -/
def heavy (L R : Finset P) (g : P → ℕ) (δ : ℝ) : Finset P :=
  expensive g δ ∪ (U P L.card ∪ U P R.card)

theorem mem_heavy {x : P} {g : P → ℕ} :
    x ∈ heavy L R g δ ↔ δ < (g x : ℝ) ∨ x ∈ U P L.card ∨ x ∈ U P R.card := by
  simp only [heavy, expensive, mem_union, mem_filter, mem_univ, true_and]

omit [PartialOrder P] in
theorem expensive_bound (g : P → ℕ) (δ : ℝ) :
    ((expensive g δ).card : ℝ) * δ ≤ ((∑ x, g x : ℕ) : ℝ) := by
  rw [← nsmul_eq_mul, ← sum_const, Nat.cast_sum]
  exact (sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => Nat.cast_nonneg _))

/-- Chain-range charges in the notation of the paper. -/
def charges (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (L R : Finset P) :=
  SparsePenalty.charge (loc A s a) (loc A s a L) (loc A s a R)

theorem heavy_bound (he : Ends C L R) (A : Finset ℤ) (s : ℤ) (a : P → ℕ)
    (hδ : 0 < δ) :
    ((heavy L R (charges A s a L R) δ).card : ℝ) ≤
      (D P : ℝ) ^ 2 * ↑(cuts (loc A s a) C) / δ + ↑(2 * D P) := by
  let g := charges A s a L R
  have h₁ : (expensive g δ).card * δ ≤ (D P : ℝ)^2 * ↑(cuts (loc A s a) C) := by
    refine (expensive_bound g δ).trans ?_
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (carrier_packing A s a he.left he.right (width_bound P))
  have h₂ : (U P L.card ∪ U P R.card).card ≤ 2 * D P := by
    have hl := (active_card_le P L.card).trans (active_le_D L.card_le_univ)
    have hr := (active_card_le P R.card).trans (active_le_D R.card_le_univ)
    exact (card_union_le _ _).trans (by omega)
  have h₃ : (heavy L R g δ).card ≤ (expensive g δ).card + 2 * D P :=
    (card_union_le _ _).trans (Nat.add_le_add_left h₂ _)
  refine (Nat.cast_le.mpr h₃).trans ?_
  rw [Nat.cast_add]
  exact add_le_add ((le_div_iff₀ hδ).mpr h₁) le_rfl

def excluded (C : Finset (Finset P)) (H : Finset P) : Finset ℕ :=
  missing C ∪ (H.image first ∪ H.image fun x => last x + 1)

theorem excluded_card (C : Finset (Finset P)) (H : Finset P) :
    (excluded C H).card ≤ (missing C).card + 2 * H.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)

theorem excluded_bound (he : Ends C L R) (hmin : penalty A s a θ = cost A s a θ C)
    (hθ : 0 < θ) (hδ : 0 < δ) :
    ((excluded C (heavy L R (charges A s a L R) δ)).card : ℝ) ≤
      penalty A s a θ / θ +
      2 * ((D P : ℝ)^2 * penalty A s a θ / δ + ↑(2 * D P)) := by
  rw [hmin]
  refine (Nat.cast_le.mpr (excluded_card C _)).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine add_le_add (missing_cost he.nested A s a hθ) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine (heavy_bound he A s a hδ).trans (add_le_add ?_ le_rfl)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cuts_le_cost A s a C hθ.le) (sq_nonneg _)) hδ.le

theorem safe_covered (hs : Disjoint c.levels (excluded C H)) : Run.Covered C c := by
  intro t ht
  have h : t ∈ C.image Finset.card := by
    by_contra hn
    exact disjoint_left.mp hs (Cell.mem_levels.mpr ht)
      (mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht.bound), hn⟩))
  exact mem_image.mp h

theorem safe_moving (hs : Disjoint c.levels (excluded C H)) : Disjoint c.Q H := by
  apply disjoint_left.mpr
  intro x hx hH
  rcases Cell.Q_switch hx with h | h
  · exact disjoint_left.mp hs (Cell.mem_levels.mpr ⟨h.1.le, h.2⟩)
      (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hH)))
  · exact disjoint_left.mp hs (Cell.mem_levels.mpr ⟨h.1.le, h.2⟩)
      (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hH)))

#print axioms missing_cost
#print axioms heavy_bound
#print axioms excluded_bound
#print axioms safe_covered
#print axioms safe_moving
end SparsePenalty
