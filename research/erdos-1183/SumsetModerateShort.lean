import SumsetModerateSeparation
import SumsetModerateMean

/-!
# The short-window bound on a clean interval

When r ≤ d, the k progression shifts give separated translates.
At small excess |T|-k, enough of them are already isolated. At
larger excess, the unused q-factors pay for the exposure cost.
The result combines both cases with the original-run window test.
The two exposure estimates are the only probabilistic inputs.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotTransfer.DefectSystem
noncomputable section
namespace SumsetModerate

variable {P : Profile} {θ : Params} {T : Finset ℤ} {I J : Window} {S : DefectSystem}
  {a : ℤ} {k d K N s : ℕ} {C L : ℝ} {Λ : Finset ℕ}

/-- In the separated case, the number of unused q-factors controls
the entire exposure loss, including all originally specified shifts. -/
private theorem short_price {w : ℝ} (hk : k ≤ s) (h : w ≤
    (xi θ-rho θ) * ((s : ℝ)-k)) :
    (2 : ℝ)^w * ((2 : ℝ)^(-(k : ℝ)) * (1-θ.p)^(s-k)) ≤ progCost θ k s := by
  rw [q_pow, decay, Nat.cast_sub hk, progCost, ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [h]

theorem short_from_sum (his : IsolatedEstimate θ K C) (hsep : SeparatedEstimate θ N C)
    (hc : 0 ≤ C) (hp : InBounds θ P) (hL : 0 ≤ L)
    (ht : Run T k a d) (hk : 2*K ≤ k) (hn : N ≤ k) (hj : J.n ≤ d) (b : Bool)
    (hs : ∑ x ∈ J.points, maskProduct P T b x ≤
      L*((2 : ℝ)^(-(k : ℝ)) * (1-θ.p)^(T.card-k))) :
    J.mean P T b ≤ C*L*progCost θ k T.card := by
  have hx := xi_pos θ
  have apply_cost (w : ℝ) (he : J.mean P T b ≤
      C*(2 : ℝ)^w * ∑ x ∈ J.points, maskProduct P T b x)
      (hw : w ≤ (xi θ-rho θ)*((T.card : ℝ)-k)) :
      J.mean P T b ≤ C*L*progCost θ k T.card := by
    apply (he.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (short_price ht.card hw) (mul_nonneg hc hL))
    exact le_of_eq (by ring)
  by_cases h : 10*(T.card-k) ≤ k
  · obtain ⟨R, hr, hcard⟩ := run_isolated ht hj
    have hi := his P hp b J T R hr (by omega)
    apply apply_cost 0 (by simpa only [Real.rpow_zero, mul_one] using hi)
    exact mul_nonneg (by unfold rho; linarith only [hx])
      (sub_nonneg.mpr (Nat.cast_le.mpr ht.card))
  · obtain ⟨R, hr, hcard, hsep'⟩ := run_separated ht hj
    apply apply_cost (omegaRate θ*T.card) (hsep P hp b J T R hr hsep' (by omega))
    have hsize : (T.card : ℝ) + 11*k ≤ 11*T.card := by
      exact_mod_cast (show T.card + 11*k ≤ 11*T.card by omega)
    have h₁ := mul_le_mul_of_nonneg_left hsize hx.le
    have h₂ := mul_nonneg hx.le (Nat.cast_nonneg T.card)
    unfold omegaRate rho
    linarith only [h₁, h₂]

theorem short_window (his : IsolatedEstimate S.θ K C)
    (hsep : SeparatedEstimate S.θ N C) (hc : 0 ≤ C) (hp : InBounds S.θ P)
    (hA : 1 ≤ S.A) (ht : Run T k a d) (hk : 2*K ≤ k) (hn : N ≤ k) (hkp : 0 < k)
    (hd : 2 ≤ d) (hj : J.n ≤ d) (hne : Near J I d) (hi : 0 < I.n) (hlen : I.n ≤ d^41)
    (hΛ : Nat.clog 2 d ∈ Λ) (hbox : k*d ≤ 2*S.R+1)
    (hclean : S.CleanOn Λ d (I.l+a) I.n P) :
    J.mean P T S.b ≤ (2*C*S.θ.c1)*progCost S.θ k T.card * d := by
  obtain ⟨hb, hb'⟩ := first_scale hd
  have hlow : 2^Nat.clog 2 d ≤ d^2 := by
    rw [sq]
    exact hb'.trans (Nat.mul_le_mul_right d hd)
  have hu : d ∈ steps (Nat.clog 2 d) :=
    mem_steps.mpr (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hv := clean_visible (c := a) hclean hi hlen hne hd hΛ hb ⟨le_rfl, by omega⟩
  have hs := full_window J hA hp ht hkp hlow hu hbox hv
  have hc₁ := zero_le_one.trans S.θ.c1_min
  refine (short_from_sum his hsep hc hp (by positivity) ht hk hn hj S.b hs).trans ?_
  have he : (J.n : ℝ)+d ≤ 2*d := by exact_mod_cast (show J.n+d ≤ 2*d by omega)
  have hcost : 0 ≤ progCost S.θ k T.card := by unfold progCost; positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he hc₁) hc) hcost).trans_eq (by ring)

#print axioms short_from_sum
#print axioms short_window
end SumsetModerate
