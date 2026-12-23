import WindowMomentSelection

/-!
# Charging the selected words

Every excluded start has zero price. Every surviving cheap start costs
at most four times the inverse disagreement rate. All other cases are
charged to an explicit collision event on the original ordered list.
No event depends on a signing decision. The two charges in the tested
case are added, regardless of what the late test will observe.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule
variable {V Q : Type} {d k t : ℕ} (S : Schedule V Q d k)


/-- The exact total scalar charge of a word. -/
def price (p : Draw t (Fin d)) (i : Fin t) : ℝ := ∑ a, S.scalar p i a

theorem charge_le_cap (hρ : S.ρ ≤ 1) (x : Fin d) {n : ℕ} (hn : n ≤ S.H) (a : ℝ) :
    S.charge x n a ≤ S.cap x a :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ ((one_le_inv₀ S.positive).mpr hρ) hn) (by positivity)

/-- Classification used to estimate the expected cost of a fresh word.
The result holds for arbitrary starts, including duplicates. -/
theorem price_case (hρ : S.ρ ≤ 1) (p : Draw t (Fin d)) (i : Fin t) :
    S.Price p i (S.price p i) := by
  have h := S.chosen p i
  have hp := S.positive
  have hinv := (one_le_inv₀ hp).mpr hρ
  unfold price scalar
  rw [Fintype.sum_bool]
  generalize S.route p i = r at h ⊢
  cases h with
  | skip _ =>
    left
    simp only [bill, add_zero]
    positivity
  | drop hr hd =>
    have he : S.bill (p i) (S.h p i) .drop true + S.bill (p i) (S.h p i) .drop false ≤
        2 ^ k := by simp [bill]
    right
    refine ⟨hr, ?_⟩
    rcases hd with (⟨hm, hh⟩ | ⟨hm, hpair⟩) | ⟨hm, ht⟩
    · exact .inl ⟨hm, hh, he⟩
    · exact .inr (.inl ⟨hm, hpair, he⟩)
    · exact .inr (.inr (.inr (.inl ⟨hm, ht, he⟩)))
  | direct hr _ hc =>
    simp only [bill, Bool.false_eq_true, ↓reduceIte, add_zero]
    rcases hc with hh | ⟨hm, hh, hH⟩
    · left
      have hle := pow_le_pow_right₀ hinv hh
      rw [pow_one] at hle
      exact mul_le_mul_of_nonneg_left hle (by norm_num)
    · right
      exact ⟨hr, .inr (.inr (.inl ⟨hm, hh, mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hinv hH.le) (by norm_num)⟩))⟩
  | cut hr hm hh h0 j hj ht _ =>
    right
    refine ⟨hr, .inr (.inr (.inr (.inr ?_)))⟩
    unfold atCut
    split
    next hlate =>
      simp only [bill, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact .inr (.inr ⟨hm, j, hlate, hj, ht, S.charge_le_cap hρ _ hh.le _⟩)
    next =>
      split
      · simp only [bill, Bool.false_eq_true, ↓reduceIte]
        exact .inr (.inl ⟨hm, h0, add_le_add (S.charge_le_cap hρ _ hh.le _)
          (S.charge_le_cap hρ _ hh.le _)⟩)
      · simp only [bill, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact .inl ⟨hm, h0, S.charge_le_cap hρ _ hh.le _⟩

/-- A uniform incidence bound on these prices is exactly the one-step
scalar budget in Plan.Local. -/
theorem plan_cost {Ω H K : Type} (T : Finset ℕ)
    (message : ℕ → Ω → H) (terminal : Ω → K)
    (f : ℕ → Fin d → Fin k → Ω → ℝ) (hρ : S.ρ ≤ 1) {C : ℝ}
    (h : ∀ W : Draw t (Fin d) → Fin t → ℝ, (∀ p i, S.Price p i (W p i)) → CostBound W C) :
    CostBound (fun p => ((S.plan t T message terminal f).terms p).price) C :=
  h S.price (S.price_case hρ)

#print axioms price_case
#print axioms plan_cost

end Schedule
end WindowMoment
