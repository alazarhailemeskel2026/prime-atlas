import WindowMoment

/-!
# Deterministic checks for the replacement hypothesis

A two-term plan can realize every kind of payment used in the short
window. Dropped words and single-cap words need only one branch.
A late-test word uses both, with the test stage deleted on the second
branch. In each case the hypotheses specify the masks and prices before
the signs and the balance inequalities for the realized factors.

These lemmas prove the within-word inequality in Plan.Local.replacement
from those inputs. They apply on each good outcome separately. Neither
the trigger nor its negation is required as a condition on any of the
sampling laws.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Plan
open Branch

variable {Ω J H K V Q : Type} {d k t : ℕ}
  {W : Plan Ω J Bool H K V Q d k t}
  {p : Draw t (Fin d)} {i : Fin t} {w : Ω} {ρ : ℝ}
  {T L : Finset J} {M R : Finset (Fin k)}

/-- The array of all stage factors for one word, in position order. -/
def array (W : Plan Ω J Bool H K V Q d k t) (p : Draw t (Fin d))
    (i : Fin t) (w : Ω) (l : Fin k) (j : J) : ℝ := W.factor j (p i) l w

/-- The scalar for restoring all deleted sentinel means. -/
def restoreCost (W : Plan Ω J Bool H K V Q d k t) (p : Draw t (Fin d))
    (i : Fin t) (ρ : ℝ) : ℝ :=
  ρ⁻¹ ^ (marks (fun r => W.upper (p r)) i).card

theorem word_kept (hk : W.keep p i) (T : Finset J) (w : Ω) (ρ : ℝ) :
    W.word T ρ p i w = W.restoreCost p i ρ * block (W.array p i w) T univ := by
  unfold word Sentinel.projected restoreCost mean block array
  rw [if_pos hk, prod_comm (s := univ) (t := T)]

/-- The fixed mask for one term. Stages outside T are irrelevant. -/
def Uses (W : Plan Ω J Bool H K V Q d k t)
    (p : Draw t (Fin d)) (i : Fin t) (a : Bool)
    (T L : Finset J) (U : Finset (Fin k)) : Prop :=
  ∀ j ∈ T, W.retain p i a j = if j ∈ L then U else ∅

theorem Uses.value {a : Bool} {U : Finset (Fin k)}
    (h : W.Uses p i a T L U) (hL : L ⊆ T) (w : Ω) :
    (∏ j ∈ T, (W.terms p).factor i a j w) = block (W.array p i w) L U := by
  rw [block_pad hL]
  apply prod_congr rfl
  intro j hj
  by_cases he : j ∈ L <;> simp [terms, h j hj, he, array]

theorem term_le (hl : Locked (W.array p i w) T univ) (a : Bool) :
    W.scalar p i a * (∏ j ∈ T, (W.terms p).factor i a j w) ≤
      (W.terms p).value T i w := by
  unfold Terms.value
  apply single_le_sum _ (mem_univ a)
  intro r _
  refine mul_nonneg (W.nonneg p i r) (prod_nonneg ?_)
  intro j hj
  exact prod_nonneg fun l _ => hl.nonneg l (mem_univ _) j hj

/-- The same branch covers words dropped either before or after the
sentinel projection. Only the latter pay for restoring erased means. -/
theorem pay_drop (hl : Locked (W.array p i w) T univ) (hp : 0 < ρ)
    (hu : W.Uses p i true T ∅ ∅)
    (hc : (if W.keep p i then W.restoreCost p i ρ else 1) * 2 ^ k ≤ W.scalar p i true) :
    W.word T ρ p i w ≤ (W.terms p).value T i w := by
  refine le_trans ?_ (term_le hl true)
  rw [hu.value (empty_subset _) w, show block (W.array p i w) ∅ ∅ = 1 by simp [block],
    mul_one]
  refine le_trans ?_ hc
  by_cases hk : W.keep p i
  · rw [word_kept hk, if_pos hk]
    apply mul_le_mul_of_nonneg_left _ (by unfold restoreCost; positivity)
    simpa [block] using hl.omit_sites (Subset.refl _)
  · simp [word, Sentinel.projected, hk]

/-- A single cap on the stages outside L. This also covers leaving
all stages in the word with cap one. -/
theorem pay_single [DecidableEq J] (hl : Locked (W.array p i w) T univ) (hp : 0 < ρ)
    (hk : W.keep p i) (hL : L ⊆ T) (hR : R.card ≤ 2) {c : ℝ} (hc : 0 ≤ c)
    (he : block (W.array p i w) (T \ L) (univ \ M) ≤ c)
    (hu : W.Uses p i true T L ((univ \ M) \ R))
    (ha : W.restoreCost p i ρ * (2 ^ M.card * c * 4) ≤ W.scalar p i true) :
    W.word T ρ p i w ≤ (W.terms p).value T i w := by
  refine le_trans ?_ (term_le hl true)
  rw [word_kept hk, hu.value hL]
  have hs := hl.single (subset_univ M) hL hR hc he
  have hv := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ W.restoreCost p i ρ by unfold restoreCost; positivity)
  rw [← mul_assoc] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right ha
    (hl.restrict hL (subset_univ _)).pos)

/-- The two scalar prices and the masks are fixed. The trigger is
used solely to deduce a pointwise sum bound. -/
theorem pay_double [DecidableEq J] (hl : Locked (W.array p i w) T univ) (hp : 0 < ρ)
    (hk : W.keep p i) (hL : L ⊆ T) (hR : R.card ≤ 2) {j : J} (hj : j ∈ L)
    {g B u v : ℝ}
    (he : block (W.array p i w) (T \ L) (univ \ M) = (2 : ℝ) ^ g)
    (hcap : g ≤ B + v / 2)
    (htest : B - u < g → (∏ l ∈ univ \ M, W.array p i w l j) ≤ (2 : ℝ) ^ (-v))
    (hu : W.Uses p i true T L ((univ \ M) \ R))
    (hu' : W.Uses p i false T (L.erase j) ((univ \ M) \ R))
    (ha : W.restoreCost p i ρ * (2 ^ M.card * 2 ^ (B - u) * 4) ≤ W.scalar p i true)
    (ha' : W.restoreCost p i ρ * (2 ^ M.card * 2 ^ (B - v / 2) * 4) ≤ W.scalar p i false) :
    W.word T ρ p i w ≤ (W.terms p).value T i w := by
  have hskip := (erase_subset j L).trans hL
  rw [word_kept hk, Terms.value, Fintype.sum_bool, hu.value hL, hu'.value hskip]
  have hs := hl.double (subset_univ M) hL hR hj he hcap htest
  have hv := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ W.restoreCost p i ρ by unfold restoreCost; positivity)
  rw [mul_add, ← mul_assoc (W.restoreCost p i ρ) (2 ^ M.card * 2 ^ (B - u) * 4),
    ← mul_assoc (W.restoreCost p i ρ) (2 ^ M.card * 2 ^ (B - v / 2) * 4)] at hv
  exact hv.trans (add_le_add
    (mul_le_mul_of_nonneg_right ha (hl.restrict hL (subset_univ _)).pos)
    (mul_le_mul_of_nonneg_right ha' (hl.restrict hskip (subset_univ _)).pos))

#print axioms pay_drop
#print axioms pay_single
#print axioms pay_double

end Plan
end WindowMoment
