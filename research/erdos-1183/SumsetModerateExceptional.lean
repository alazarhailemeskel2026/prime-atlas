import SumsetModerateSmall

/-!
# The exceptional decisions at small excess

In the case k < 100z, the common-weight antichain from the
small-excess theorem has the same step as any longest progression.
Each lighter atom meets it in a comparison. Among all persistent
ideals, those making one of the exceptional decisions of
WeightEqual have proportion at most 2^(-.008Z). No choice of
partition or characterisation of its central ideals is assumed.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {T : Finset ℤ} {H : Candidate} {a : ℤ} {k d D v : ℕ}
  {U : Finset H.carrier}

theorem Dominance.step (h : Dominance T H a d k U D v) {b e l : ℕ}
    (hl : WeightEqual.Longest (WeightedPoset.support H.weight) b e l) : D = e := by
  apply h.equal.longest _ b e l hl
  rw [← supp_card]
  have := h.many
  omega

theorem Dominance.meets (h : Dominance T H a d k U D v)
    (x : H.carrier) (hx : H.weight x < D) : ∃ y ∈ U, x ≤ y ∨ y ≤ x := by
  by_contra! hn
  have hs : U ⊆ WeightEqual.free U x := fun y hy =>
    WeightEqual.mem_free.mpr ⟨hy, hn y hy⟩
  have hi := h.equal.incomparable x hx
  rw [← supp_card] at hi
  have := card_le_card hs
  have := card_pos.mpr h.equal.nonempty
  have := h.many
  omega

private theorem poly (z : ℕ) (hz : 1000000 ≤ z) :
    (z : ℝ) ≤ (2 : ℝ)^((z : ℝ)/100) := by
  have hp (n : ℕ) (hn : 20 ≤ n) : 100*(n+1) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [pow_succ]
      omega
  have hq : z ≤ 2^(z/100) := (show z ≤ 100*(z/100+1) by omega).trans
    (hp _ (by omega))
  have hl : ((z/100 : ℕ) : ℝ)*100 ≤ z := by
    exact_mod_cast (Nat.div_mul_le_self z 100)
  calc
    (z : ℝ) ≤ (2 : ℝ)^(z/100 : ℕ) := by exact_mod_cast hq
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hl])

theorem subset_height (hu : WeightEqual.AC U) : (U.card : ℝ) ≤ height H := by
  have hp : 2^U.card ≤ H.size := WeightEqual.antichain_ideal_count hu
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
  rw [height_power, Real.rpow_natCast]
  exact_mod_cast hp

theorem Dominance.exceptional_cost (h : Dominance T H a d k U D v)
    (hz : 1000000 ≤ (supp H).card) (hZ : (maskSum T (supp H)).card < 102*(supp H).card) :
    ((WeightEqual.exceptionalIdeals H.weight U D).card : ℝ) ≤
      H.size * (2 : ℝ)^(-(8/1000:ℝ)*(maskSum T (supp H)).card) := by
  let z := (supp H).card
  let m := U.card
  have hm : 9999*z ≤ 10000*m := h.many
  have hms : m ≤ z := by
    have := (support_run h.equal).card
    exact le_trans (Nat.le_add_right U.card 1) this
  have he := h.equal.exceptional
  rw [← supp_card] at he
  have ht : (m : ℝ) ≤ height H := subset_height h.equal.antichain
  have h₁ : (9999 : ℝ)*z ≤ 10000*m := by exact_mod_cast hm
  have h₂ : ((maskSum T (supp H)).card : ℝ) < 102*z := by exact_mod_cast hZ
  have h₃ := poly z hz
  calc
    _ ≤ (z : ℝ)*(2 : ℝ)^(2*(z-m) : ℕ) := by exact_mod_cast he
    _ ≤ (2 : ℝ)^((z : ℝ)/100)*(2 : ℝ)^(2*(z-m) : ℕ) :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ ≤ (H.size : ℝ)*(2 : ℝ)^(-(8/1000:ℝ)*(maskSum T (supp H)).card) := by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hms,
        ← height_power, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [ht, h₁, h₂, Nat.cast_nonneg (α := ℝ) z]

#print axioms Dominance.step
#print axioms Dominance.meets
#print axioms Dominance.exceptional_cost
end SumsetModerate
