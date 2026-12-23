import WeightStabilityReduce

/-!
# Sharp stability when almost all support points form one progression

Write k = z - l. Suppose the number of ideals has logarithm above l.
After a bounded-comparability reduction costing at most half a bit per
removed element, the residual order has at least z - 2k elements and
deficit at most 2k. It therefore has an equal-weight antichain missing
at most 24k elements, when k is sufficiently small compared with z.

Discarding the neighbors of these exceptions leaves isolated elements
covering more than half the residual support. The progression obtained
from them accounts for the size of the entire residual order. Thus only
the cost of the removed elements is needed, which can be made at most
α k. All thresholds are uniform in the poset and weights.
-/

set_option autoImplicit false
namespace WeightStability
open Finset WeightedPoset WeightEqual
variable {P : Type} [PartialOrder P] [Fintype P]
variable {a : P → ℕ} {W : Finset P} {c b d l : ℕ} {γ : ℝ}

/-- The number of elements bounds the binary logarithm of the ideal count. -/
theorem log_ideals_le (P : Type) [PartialOrder P] [Fintype P] :
    Real.logb 2 (ideals P).card ≤ (Fintype.card P : ℝ) := by
  have ht := (support_bounds (fun _ : P => 1) (fun _ => Nat.zero_lt_one)).2.2
  have hc : (ideals P).card ≤ 3^(0 : ℕ) * 2^Fintype.card P := by simpa using ht
  have hh : 0 < (ideals P).card := card_pos.mpr ⟨∅, empty_ideal⟩
  simpa only [Nat.cast_zero, zero_mul, zero_add] using log_count hh hc

theorem length_le {S : Finset ℕ} (hp : Longest S b d l) : l ≤ S.card := by
  have h := card_le_card hp.2.1
  rwa [prog_card _ hp.1] at h

theorem length_gap {S : Finset ℕ} (hp : Longest S b d l) :
    0 ≤ (S.card : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast length_le hp)

/-- The amount of reduction and the deficit of its output are both
controlled by the original number of points outside the progression. -/
theorem reduction_near (ha : ∀ x, 0 < a x) (hr : Reduction a W c γ)
    (hγ : γ ≤ 1/2) (hl : (l : ℝ) < Real.logb 2 (ideals P).card) :
    ((support a).card : ℝ) - W.card ≤ 2 * (((support a).card : ℝ) - l) ∧
    deficit (fun x : W => a x.val) ≤ 2 * (((support a).card : ℝ) - l) := by
  obtain ⟨s, hs⟩ := hr.translate
  have hn : (Fintype.card P : ℝ) ≤ (support a).card := by
    have hh := (support_bounds a ha).1
    exact_mod_cast (show Fintype.card P ≤ (support a).card by omega)
  have hw : (W.card : ℝ) ≤ Fintype.card P := by exact_mod_cast W.card_le_univ
  have he := mul_le_mul_of_nonneg_right hγ (sub_nonneg.mpr hw)
  have hq := log_ideals_le ↥W
  rw [Fintype.card_coe] at hq
  have hx := hr.loss
  have hs' : ((support (fun x : W => a x.val)).card : ℝ) ≤ (support a).card := by
    exact_mod_cast translate_card hs
  have hk : ((support a).card : ℝ) - W.card ≤ 2 * (((support a).card : ℝ) - l) := by
    linarith only [hn, he, hq, hx, hl]
  refine ⟨hk, ?_⟩
  unfold deficit
  linarith only [hk, hn, hs', hx, he, hl]

/-- Finite near-full estimate. The degree includes self-comparisons. -/
theorem near_reduction (ha : ∀ x, 0 < a x) (hp : Longest (support a) b d l)
    (hr : Reduction a W c γ) (hγ : 0 < γ) (hγ' : γ ≤ 1/2)
    (hnear : 48 * ((c : ℝ) + 1) * (((support a).card : ℝ) - l) < (support a).card) :
    Real.logb 2 (ideals P).card ≤ (l : ℝ) + 2*γ * (((support a).card : ℝ) - l) := by
  let k : ℝ := ((support a).card : ℝ) - l
  have hk : 0 ≤ k := length_gap hp
  change 48 * ((c : ℝ) + 1) * k < (support a).card at hnear
  change _ ≤ (l : ℝ) + 2*γ*k
  by_cases hl : Real.logb 2 (ideals P).card ≤ (l : ℝ)
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  let v := fun x : W => a x.val
  have hv (x : W) : 0 < v x := ha x.val
  obtain ⟨hs, hδ⟩ := reduction_near ha hr hγ' (lt_of_not_ge hl)
  change ((support a).card : ℝ) - W.card ≤ 2*k at hs
  change deficit v ≤ 2*k at hδ
  have hcw : (W.card : ℝ) ≤ (support v).card := by
    have hh := (support_bounds v hv).1
    rw [Fintype.card_coe] at hh
    exact_mod_cast (show W.card ≤ (support v).card by omega)
  have hc : 0 ≤ (c : ℝ) := by positivity
  have hsmall : 12 * deficit v < (support v).card := by
    linarith only [hδ, hs, hcw, hnear, hk, mul_nonneg hc hk]
  obtain ⟨U, e, hu, _, he, hw, hsize⟩ := dominant hv hsmall
  obtain ⟨V, hsub, hi, hvcard⟩ := isolated_class hr.bounded hu
  have hm : (W.card : ℝ) - U.card ≤ 24*k := by
    linarith only [hsize, hδ, hcw]
  have hh : (Fintype.card ↥W : ℝ) ≤ (V.card : ℝ) +
      ((Fintype.card ↥W - U.card : ℕ) : ℝ) * (c : ℝ) := by exact_mod_cast hvcard
  rw [Nat.cast_sub U.card_le_univ, Fintype.card_coe] at hh
  obtain ⟨s, hshift⟩ := hr.translate
  have hz : ((support v).card : ℝ) ≤ (support a).card := by
    exact_mod_cast translate_card hshift
  have hbig : (support v).card < 2 * (V.card + 1) := by
    have hbig' : ((support v).card : ℝ) < 2 * ((V.card : ℝ) + 1) := by
      linarith only [hz, hs, hnear, hh, hk, mul_le_mul_of_nonneg_right hm hc]
    exact_mod_cast hbig'
  have hap := isolated_long hv hi (fun y hy => hw y (hsub hy)) he hbig
  have hle := hp.2.2 _ _ _ he (translate_progression hshift hap)
  rw [Fintype.card_coe] at hle
  have hw' : (W.card : ℝ) ≤ l := by exact_mod_cast (show W.card ≤ l by omega)
  have hq := log_ideals_le ↥W
  rw [Fintype.card_coe] at hq
  have hn : (Fintype.card P : ℝ) ≤ (support a).card := by
    have hh' := (support_bounds a ha).1
    exact_mod_cast (show Fintype.card P ≤ (support a).card by omega)
  have hcost := mul_le_mul_of_nonneg_left (show (Fintype.card P : ℝ) - W.card ≤ 2*k by
    linarith only [hn, hs]) hγ.le
  linarith only [hq, hr.loss, hcost, hw']

/-- No additive constant is needed in a sufficiently small neighborhood
of a full progression. -/
theorem near (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Type) [PartialOrder P] [Fintype P] (a : P → ℕ),
      (∀ x, 0 < a x) → ∀ b d l : ℕ, Longest (support a) b d l →
      C * (((support a).card : ℝ) - l) < (support a).card →
      Real.logb 2 (ideals P).card ≤ (l : ℝ) + α * (((support a).card : ℝ) - l) := by
  let γ := min (1/2 : ℝ) (α/2)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ' : γ ≤ 1/2 := min_le_left _ _
  have hγa : 2*γ ≤ α := by linarith only [show γ ≤ α/2 from min_le_right _ _]
  obtain ⟨c, _, hred⟩ := reduce γ hγ
  refine ⟨48 * ((c : ℝ) + 1), by positivity, ?_⟩
  intro P _ _ a ha b d l hp hn
  obtain ⟨W, hw⟩ := hred P a
  exact (near_reduction ha hp hw hγ hγ' hn).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hγa (length_gap hp)))

#print axioms reduction_near
#print axioms near_reduction
#print axioms near
end WeightStability
