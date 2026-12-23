import StageRawDefs

/-!
# A two-sided late balance test on the fair cube

For either target sign, the raw product with coefficient ±1/3 has
mean one. Its value is (4/3)^u times 2^(-c), where u is the number
of tested sites and c the number of occurrences of the target sign.
The counting bound for c < u/10 and a union over the two signs give
the probability bound 2(2^0.1 · 3/4)^u. The same event is invariant
under reversal and depends only on the tested sites.
-/

set_option autoImplicit false
open Finset PredictableSigns Real
open scoped Classical
noncomputable section

namespace StageRaw

variable {V J : Type}

theorem balanceRate_pos : 0 < balanceRate := by
  unfold balanceRate
  positivity

/-- A convenient base-two estimate for the later incidence calculation. -/
theorem balanceRate_le : balanceRate ≤ (2 : ℝ) ^ (-0.25 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (show 20 ≠ (0 : ℕ) by decide) (by positivity)
  unfold balanceRate
  rw [div_pow, mul_pow, ← rpow_mul_natCast (by norm_num), ← rpow_mul_natCast (by norm_num)]
  rw [show (0.1 : ℝ) * (20 : ℕ) = ((2 : ℕ) : ℝ) by norm_num,
    show (-0.25 : ℝ) * (20 : ℕ) = -((5 : ℕ) : ℝ) by norm_num,
    rpow_natCast, rpow_neg (by norm_num), rpow_natCast]
  norm_num

section Local

variable {U : Finset V} {x y : Config V}

theorem balanced_agree (h : ∀ v ∈ U, x v = y v) : Balanced U x ↔ Balanced U y := by
  have he (b : Bool) : (U.filter fun v => x v = b) = U.filter fun v => y v = b := by
    apply filter_congr
    intro v hv
    rw [h v hv]
  simp only [Balanced, he]

theorem balanced_reverse (U : Finset V) (x : Config V) :
    Balanced U (fun v => !(x v)) ↔ Balanced U x := by
  have he (b : Bool) :
      (U.filter fun v => (!(x v)) = b) = U.filter fun v => x v = !b := by
    apply filter_congr
    intro v _
    cases x v <;> cases b <;> decide
  constructor
  · intro h b
    simpa only [he, Bool.not_not] using h (!b)
  · intro h b
    simpa only [he] using h (!b)

end Local

section Tests

variable [Fintype V] [LinearOrder V] {U : Finset V} {x : Config V}

theorem mem_lateFailure : x ∈ lateFailure U ↔ ¬Balanced U x :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem late_empty (h : ¬ U.Nonempty) : lateFailure U = ∅ := by
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  ext x
  simp [mem_lateFailure, Balanced]

theorem late_localized (F : Finset J) (U : J → Finset V) :
    Localized (fun j => lateFailure (U j)) F U := by
  intro j _ x y he hx
  exact mem_lateFailure.mpr (fun h => mem_lateFailure.mp hx ((balanced_agree he).mpr h))

theorem late_symmetric (F : Finset J) (U : J → Finset V) :
    SymmetricFamily (fun j => lateFailure (U j)) F U := by
  intro j hj
  refine ⟨j, hj, rfl, ?_⟩
  intro x hx
  have he : flip (fun _ => True) x = (fun v => !(x v)) := by
    funext v
    exact if_pos trivial
  rw [he] at hx
  exact mem_lateFailure.mpr fun h => mem_lateFailure.mp hx ((balanced_reverse _ _).mpr h)

/-- One orientation violates the prescribed lower count. -/
def scarce (U : Finset V) (b : Bool) : Finset (Config V) :=
  univ.filter fun x => 10 * (U.filter fun v => x v = b).card < U.card

theorem late_eq_union (U : Finset V) :
    lateFailure U = scarce U true ∪ scarce U false := by
  ext x
  simp only [mem_lateFailure, Balanced, mem_union, scarce, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_contra hn
    apply h
    intro b
    cases b
    · exact le_of_not_gt fun hb => hn (Or.inr hb)
    · exact le_of_not_gt fun hb => hn (Or.inl hb)
  · rintro (h | h) ht
    · exact h.not_ge (ht true)
    · exact h.not_ge (ht false)

private def direction (b : Bool) : ℝ := if b then -(1/3) else 1/3

omit [Fintype V] [LinearOrder V] in
private theorem scarce_product (U : Finset V) (b : Bool) (x : Config V) :
    (∏ v ∈ U, (1 + direction b * raw v x)) =
      (4/3 : ℝ) ^ U.card * ((2 : ℝ) ^ (U.filter fun v => x v = b).card)⁻¹ := by
  have he (v : V) : 1 + direction b * raw v x =
      (4/3 : ℝ) * if x v = b then (2 : ℝ)⁻¹ else 1 := by
    cases b <;> cases hv : x v <;> norm_num [direction, raw, hv]
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, ← prod_filter, prod_const, inv_pow]

private theorem scarce_lower (b : Bool) (h : x ∈ scarce U b) :
    (balanceRate ^ U.card)⁻¹ ≤ ∏ v ∈ U, (1 + direction b * raw v x) := by
  let c := (U.filter fun v => x v = b).card
  have hc : 10 * c < U.card := (mem_filter.mp h).2
  have hp : (2 : ℝ) ^ c ≤ ((2 : ℝ) ^ (0.1 : ℝ)) ^ U.card := by
    rw [← rpow_mul_natCast (by norm_num), ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have h' : 10 * (c : ℝ) < U.card := by exact_mod_cast hc
    linarith
  have he : balanceRate⁻¹ = (4/3 : ℝ) * ((2 : ℝ) ^ (0.1 : ℝ))⁻¹ := by
    rw [balanceRate, div_eq_mul_inv, mul_inv_rev, mul_inv_rev, inv_inv, div_eq_mul_inv]
    ring
  rw [scarce_product, ← inv_pow, he, mul_pow, inv_pow]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hp) (by positivity)

/-- Probability for the failure of one orientation. -/
theorem scarce_probability (U : Finset V) (b : Bool) :
    probability (scarce U b) ≤ balanceRate ^ U.card := by
  have hs : ∀ _v ∈ U, -1 ≤ direction b ∧ direction b ≤ 1 := by
    intro _ _
    cases b <;> norm_num [direction]
  have he := raw_witness_bound (a := fun _ => direction b) hs (scarce U b)
    (fun _ h => scarce_lower b h)
  have hp : (0 : ℝ) < Fintype.card (Config V) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos balanceRate_pos _)] at he
  rw [probability, div_le_iff₀ hp, mul_comm]
  exact he

/-- The late test fails with probability at most twice the
one-orientation estimate, whether or not the events overlap. -/
theorem late_probability (U : Finset V) :
    probability (lateFailure U) ≤ 2 * balanceRate ^ U.card := by
  rw [late_eq_union, two_mul]
  apply le_trans _ (add_le_add (scarce_probability U true) (scarce_probability U false))
  unfold probability
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (Nat.cast_nonneg _)

theorem late_charge (U : J → Finset V) (j : J) :
    fairCharge (fun i => lateFailure (U i)) j ≤ 4 * balanceRate ^ (U j).card := by
  change 2 * ((lateFailure (U j)).card : ℝ) / Fintype.card (Config V) ≤ _
  rw [mul_div_assoc]
  have h := mul_le_mul_of_nonneg_left (late_probability (U j)) (show (0 : ℝ) ≤ 2 by norm_num)
  unfold probability at h
  linarith only [h]

end Tests
#print axioms late_localized
#print axioms late_symmetric
#print axioms balanceRate_le
#print axioms scarce_probability
#print axioms late_probability
#print axioms late_charge

end StageRaw
