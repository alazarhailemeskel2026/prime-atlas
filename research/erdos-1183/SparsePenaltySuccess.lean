import SparsePenaltyClosing
import SparsePenaltyFailures

/-!
# From the finite tests to a pointwise bound

For each smaller window the successful trials control every required
model. Large masks can first be cut down to exactly ⌊X⌋ shifts because
the unpenalized trial then suffices. Combining these estimates with the
deterministic decomposition leaves only the exceptional width event.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open PilotTransfer (Signs)
open scoped Classical

variable {A S : Finset ℤ} {X C : ℝ} {w : Signs}

theorem trial_success (hx : 16 ≤ X) (hc : 1 ≤ C) (hn : ¬ smallerFailure A S C X w) :
    Smaller A S {z | w z = true} (X^60) (X^400) (smallerCoeff C X) (2*C/X^6)
      rho price scale := by
  intro l hl r hr _ B h₁ h₂ T ht hz Q ord fin b v hb hf hcap htest
  have hC := zero_le_one.trans hc
  have near : Near X B.card := ⟨hx, h₁, h₂⟩
  have hv (V : Finset ℤ) (hvt : V ⊆ T) (d : Bool) :
      (trial B V C d).Valid {z | w z = true} b v :=
    ⟨hb, hcap, hf, fun I hi t h => htest I hi t (hvt h)⟩
  have hscore (V : Finset ℤ) (hvt : V ⊆ T) (d : Bool) :
      (trial B V C d).score b v ≤ (trial B V C d).signal w :=
    (trial B V C d).le_optimum (.model (hv V hvt d))
  have he : 2 * target C B.card ≤ 2*C/X^6 * B.card := near.error hC
  have hpen := penalty_nonneg B v b (price_nonneg B.card)
  have hpow := pow_nonneg rho_pos.le (T.card - 1)
  by_cases hlen : T.card ≤ ⌊X⌋₊
  · let q : Query := ((l,r),T)
    have hq : q ∈ queries A S X := mem_queries.mpr ⟨⟨hl, hr⟩, ht, hlen⟩
    have ht' : (trial B T C true).signal w ≤ 2 * target C B.card :=
      le_of_not_gt fun h => hn ⟨q, hq, .inl ⟨⟨near, hz⟩, h⟩⟩
    have hs := (hscore T Subset.rfl true).trans ht'
    rw [Test.score, trial_mult T near.nonempty hC] at hs
    exact (sub_le_iff_le_add'.mp hs).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (near.coefficient hC) hpow)
        hpen) he)
  · obtain ⟨V, hvt, hvk⟩ := exists_subset_card_eq (not_le.mp hlen).le
    let q : Query := ((l,r),V)
    have hq : q ∈ queries A S X := mem_queries.mpr ⟨⟨hl,hr⟩, hvt.trans ht, hvk.le⟩
    have ht' : (trial B V C false).signal w ≤ 2 * target C B.card :=
      le_of_not_gt fun h => hn ⟨q, hq, .inr ⟨⟨near, hvk⟩, h⟩⟩
    have hs := (hscore V hvt false).trans ht'
    rw [Test.score, trial_zero, zero_mul, sub_zero] at hs
    exact hs.trans (he.trans (le_add_of_nonneg_left (mul_nonneg
      (mul_nonneg (smaller_bounds hx hc).1 hpow) hpen)))

theorem price_comparison (hx : 16 ≤ X) :
    ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X^400 → 0 ≤ price n ∧ price n ≤ X^80 := by
  have hx' : 0 < X := by linarith
  intro n _ hn
  refine ⟨price_nonneg n, ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (pow_nonneg hx'.le _)
  rw [price, ← pow_mul, ← pow_mul]
  change scale n ^ 1000 ≤ X ^ 400
  rw [scale_pow]
  exact hn

theorem successful_score (hA : 0 < A.card) (hX : X = scale A.card) (hx : 16 ≤ X)
    (hc : 1 ≤ C) (hz : (0 : ℤ) ∈ S) (hs : 1/X ≤ rho ^ (S.card-1))
    (hw : WidthEvent (trial A S C true) X {z | w z = true})
    (hn : ¬ smallerFailure A S C X w) :
    (trial A S C true).signal w ≤ X^850 := by
  have hx' : 1 ≤ X := by linarith
  have h₁ := one_le_pow₀ hx' (n := 120)
  have hk : (⌈X^120⌉₊ : ℝ) ≤ 2 * X^120 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le.trans (by linarith only [h₁])
  have hm : (trial A S C true).multiplier = leading C X * rho^(S.card-1) := by
    rw [trial_mult S hA (zero_le_one.trans hc), hX]
    rfl
  have hp : (trial A S C true).price = X ^ 200 := by rw [hX]; rfl
  exact good_bound (trial A S C true) hx hc (Nat.le_ceil _) hk hz rho_pos.le rho_discount
    hs hp hm hw (price_comparison hx)
    (fun _ hl hu _ hd => Near.width_le ⟨hx, hl, hu⟩ hd) (trial_success hx hc hn)

#print axioms trial_success
#print axioms successful_score
end SparsePenalty
