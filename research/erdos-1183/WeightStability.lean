import WeightStabilityBounded
import WeightStabilityNear

/-!
# Progression stability for the support of an ideal lattice

For every α > 0 there is one constant C valid simultaneously for every
finite poset with positive integer weights. If h counts ideals, z counts
their distinct total weights and l is the longest progression length,
then log₂ h ≤ l + α(z-l) + C.

The bounded-comparability estimate has an explicit error of order z^(5/6).
The interval reduction turns this into an arbitrarily small coefficient
on z. For supports nearly filled by one progression, the separate estimate
from isolated antichains charges only the points outside that progression.
The last theorem gives the uniform bound including the empty poset.
-/

set_option autoImplicit false
namespace WeightStability
open Finset WeightedPoset WeightEqual

/-- The integer coefficient in the bounded-comparability estimate. -/
def cost (c : ℕ) : ℕ := 2 * (c * (c+1)) + (c * (c+1))^2

/-- Explicit bounded-comparability estimate when z ≤ Cn. The exponent
may be taken to be 5/6, or in particular 19/20. Here b counts only
comparisons with other elements. -/
theorem bounded_rate {P : Type} [PartialOrder P] [Fintype P] {a : P → ℕ}
    {b s d l : ℕ} (hc : Bounded P (b+1))
    (ha : ∀ x, 0 < a x) (hp : Longest (support a) s d l)
    {C : ℝ} (hC : 1 ≤ C) (hz : ((support a).card : ℝ) ≤ C * Fintype.card P)
    {p : ℝ} (he : 5/6 ≤ p) :
    (Fintype.card P : ℝ) ≤ (l : ℝ) +
      (cost (b+1) : ℝ) * (64*C)^(5/6 : ℝ) * (Fintype.card P : ℝ)^p := by
  obtain ⟨t, _, _, ht, hn⟩ := bounded_progression hc (Nat.zero_lt_succ _) ha hp
  have hnp : (1 : ℝ) ≤ Fintype.card P := by
    have hz' := (support_bounds a ha).1
    have hpos : 0 < Fintype.card P := by
      by_contra! h
      have hzero : Fintype.card P = 0 := by omega
      rw [hzero, Nat.cast_zero, mul_zero] at hz
      have hh : (0 : ℝ) < (support a).card := Nat.cast_pos.mpr (by omega)
      exact hh.not_ge hz
    exact_mod_cast hpos
  have hc0 : 0 ≤ C := le_trans zero_le_one hC
  have ht' : (t : ℝ)^6 ≤ 64*C*Fintype.card P := by
    have h1 : (t : ℝ)^6 ≤ 64*((support a).card : ℝ) := by exact_mod_cast ht
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz (by norm_num))
  have hpow := Real.rpow_le_rpow (by positivity) ht' (by norm_num : (0 : ℝ) ≤ 5/6)
  rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ t),
    show ((6 : ℕ) : ℝ) * (5/6 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 64*C) (by positivity)] at hpow
  have hle := hpow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hnp he) (by positivity))
  have hbase : (Fintype.card P : ℝ) ≤ (l : ℝ) + (cost (b+1) : ℝ)*(t : ℝ)^5 := by
    change Fintype.card P ≤ l + cost (b+1)*t^5 at hn
    exact_mod_cast hn
  rw [mul_assoc]
  exact hbase.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity)))

private theorem fifth_error {M t z γ : ℝ} (hm : 0 ≤ M) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hγ : 0 < γ) (h : t^6 ≤ 64*z) :
    M*t^5 ≤ γ*z + M*(64*M/γ)^5 := by
  rcases le_total t (64*M/γ) with hsmall | hlarge
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hsmall 5) hm).trans
      (le_add_of_nonneg_left (mul_nonneg hγ.le hz))
  · have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hlarge) (pow_nonneg ht 5)
    have h2 := mul_le_mul_of_nonneg_left h hγ.le
    have hm' : 0 ≤ M*(64*M/γ)^5 := by positivity
    linarith only [h1, h2, hm']

/-- A uniform linear error term in the support size, with an explicit
constant depending only on the degree and error rate. -/
theorem bounded_linear {P : Type} [PartialOrder P] [Fintype P] {a : P → ℕ}
    {c b d l : ℕ} (hc : Bounded P c) (hc' : 0 < c) (ha : ∀ x, 0 < a x)
    (hp : Longest (support a) b d l) {γ : ℝ} (hγ : 0 < γ) :
    (Fintype.card P : ℝ) ≤ (l : ℝ) + γ * (support a).card +
      (cost c : ℝ)*(64*(cost c : ℝ)/γ)^5 := by
  obtain ⟨t, _, _, ht, hn⟩ := bounded_progression hc hc' ha hp
  have ht' : (t : ℝ)^6 ≤ 64*((support a).card : ℝ) := by exact_mod_cast ht
  have hn' : (Fintype.card P : ℝ) ≤ (l : ℝ) + (cost c : ℝ)*(t : ℝ)^5 := by
    change Fintype.card P ≤ l + cost c*t^5 at hn
    exact_mod_cast hn
  have h := fifth_error (by positivity : (0 : ℝ) ≤ cost c) (by positivity)
    (by positivity) hγ ht'
  linarith only [hn', h]

/-- A coarse bound valid at every size, before passing to large supports. -/
theorem coarse_uniform (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Type) [PartialOrder P] [Fintype P] (a : P → ℕ),
      (∀ x, 0 < a x) → ∀ b d l : ℕ, Longest (support a) b d l →
      Real.logb 2 (ideals P).card ≤ (l : ℝ) + γ * (support a).card + C := by
  have hhalf : 0 < γ/2 := by positivity
  obtain ⟨c, hc, hred⟩ := reduce (γ/2) hhalf
  refine ⟨(cost c : ℝ)*(64*(cost c : ℝ)/(γ/2))^5, by positivity, ?_⟩
  intro P _ _ a ha b d l hp
  obtain ⟨W, hw⟩ := hred P a
  let v := fun x : W => a x.val
  have hv (x : W) : 0 < v x := ha x.val
  obtain ⟨s, hs⟩ := hw.translate
  obtain ⟨b', d', l', hp'⟩ := longest_exists (support v)
  have hl := hp.2.2 _ d' l' hp'.1 (translate_progression hs hp'.2.1)
  have hlen : (l' : ℝ) ≤ l := by exact_mod_cast hl
  have hz : ((support v).card : ℝ) ≤ (support a).card := by exact_mod_cast translate_card hs
  have hn : (Fintype.card P : ℝ) ≤ (support a).card := by
    have hh := (support_bounds a ha).1
    exact_mod_cast (show Fintype.card P ≤ (support a).card by omega)
  have hq := log_ideals_le ↥W
  have hres := bounded_linear hw.bounded hc hv hp' hhalf
  rw [Fintype.card_coe] at hq hres
  have hk := mul_le_mul_of_nonneg_left hz hhalf.le
  have hcost := mul_le_mul_of_nonneg_left (show (Fintype.card P : ℝ) - W.card ≤
    (support a).card from (sub_le_self _ (by positivity)).trans hn) hhalf.le
  linarith only [hw.loss, hq, hres, hk, hlen, hcost]

/-- The coarse estimate with no constant beyond a uniform size threshold. -/
theorem coarse (γ : ℝ) (hγ : 0 < γ) :
    ∃ Z : ℕ, ∀ (P : Type) [PartialOrder P] [Fintype P] (a : P → ℕ),
      (∀ x, 0 < a x) → ∀ b d l : ℕ, Longest (support a) b d l →
      Z ≤ (support a).card →
      Real.logb 2 (ideals P).card ≤ (l : ℝ) + γ * (support a).card := by
  have hhalf : 0 < γ/2 := by positivity
  obtain ⟨C, _, hb⟩ := coarse_uniform (γ/2) hhalf
  obtain ⟨Z, hz⟩ := exists_nat_gt (C/(γ/2))
  refine ⟨Z, ?_⟩
  intro P _ _ a ha b d l hp hsize
  have h' : C/(γ/2) < ((support a).card : ℝ) := hz.trans_le (by exact_mod_cast hsize)
  have hh := (div_lt_iff₀ hhalf).mp h'
  linarith only [hb P a ha b d l hp, hh]

/-- Progression stability. The additive constant is chosen before the
poset, its weights, or any choice of longest progression. -/
theorem stability (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Type) [PartialOrder P] [Fintype P] (a : P → ℕ),
      (∀ x, 0 < a x) → ∀ b d l : ℕ, Longest (support a) b d l →
      Real.logb 2 (ideals P).card ≤
        (l : ℝ) + α * (((support a).card : ℝ) - l) + C := by
  obtain ⟨M, hm, hn⟩ := near α hα
  obtain ⟨C, hc, hg⟩ := coarse_uniform (α/M) (div_pos hα hm)
  refine ⟨C, hc, ?_⟩
  intro P _ _ a ha b d l hp
  rcases lt_or_ge (M * (((support a).card : ℝ) - l)) ((support a).card : ℝ) with h | h
  · exact (hn P a ha b d l hp h).trans (le_add_of_nonneg_right hc)
  · have hcost := mul_le_mul_of_nonneg_left h (div_pos hα hm).le
    rw [← mul_assoc, div_mul_cancel₀ α hm.ne'] at hcost
    exact (hg P a ha b d l hp).trans (add_le_add (add_le_add le_rfl hcost) le_rfl)

#print axioms bounded_rate
#print axioms bounded_linear
#print axioms coarse_uniform
#print axioms coarse
#print axioms stability
end WeightStability
