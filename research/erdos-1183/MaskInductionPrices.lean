import MaskInductionProducts

/-!
# Prices for the individual selected products

An unpadded product uses the moving-window means with the full
persistent multiplier. For a padded product we charge the clean
progression estimate after a quantitative bound on the step loss
and the number of allowed assignments. Very short unpadded products
can instead be discarded using the larger available padding charge.

These results turn separate local hypotheses into the per-product
inequalities of the induction. The scale used for progression
stability is independent of the constant paying for the estimates.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {B R F Q : Finset H.carrier}
    {D : Finset (Finset H.carrier)} {T : Finset ℤ} {I : Window} {P : Profile}
    {G : Grid} {L i j N : ℕ} {a : ℤ} {b : Bool} {w : Signs}
    {θ : Params} {c : Scale} {f v : ℝ}

theorem dyadic_decay (v : ℝ) (j : ℕ) :
    ((2^j : ℕ) : ℝ) ^ (-v) = decay v j := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (j : ℝ), decay]

theorem charge_error (X : Charges H) (hl : L = 2^(X.label i)) (hf : 0 ≤ f)
    (hc : 12 ≤ c.C)
    (hm : G.base.n + G.pad ≤ 2 * (X.fixed i + X.mass i)) :
    f * (L:ℝ)^(-0.008:ℝ) * 6 * ((G.base.n : ℝ) + G.pad) ≤
      c.C * f * X.item errorRate i := by
  have he : (L:ℝ)^(-0.008:ℝ) = decay errorRate (X.label i) := by
    rw [hl, show (-0.008:ℝ) = -errorRate by unfold errorRate; norm_num, dyadic_decay]
  have h : (G.base.n:ℝ)+G.pad ≤ 2 * ((X.fixed i:ℝ)+X.mass i) := by exact_mod_cast hm
  rw [he, Charges.item]
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg hf (decay_pos _ _).le) (by norm_num))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hf)
    (mul_nonneg (decay_pos _ _).le (by positivity)))
  exact le_of_eq (by ring)

/-- A product spans at most |F| + |Q| + 1 ordinary levels. -/
theorem Chosen.level_count (h : Chosen H B R F Q D) :
    (D.image Finset.card).card ≤ LevelProduct.J F + WeightedPoset.mass H.weight Q + 1 := by
  have hsub : D.image Finset.card ⊆ Icc B.card (B.card + F.card + Q.card) := by
    intro j hj
    obtain ⟨K,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨A,hA,C,hC,rfl⟩ := h.product.iff_fill.mp (h.subset hk)
    rw [h.product.fill_card hA hC, mem_Icc]
    have ha := card_le_card (mem_local.mp hA).1
    have hc := card_le_card (mem_local.mp hC).1
    omega
  refine (card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  have h₁ := J_lower F
  have h₂ := WeightedPoset.card_le_mass H.weight H.positive Q
  omega

theorem Chosen.small_count (h : Chosen H B R F Q D)
    (hs : ∀ J ∈ D, (LevelProduct.J (U H.carrier J.card) : ℝ) ≤ (L:ℝ)^(0.0005:ℝ))
    (hl : 1 ≤ L) (hr : (WeightedPoset.mass H.weight Q : ℝ) + 1 ≤ (L:ℝ)^(0.2:ℝ)) :
    (D.card : ℝ) ≤ 2 * (L:ℝ)^(0.2005:ℝ) := by
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hpos : 0 < (L:ℝ) := zero_lt_one.trans_le hp
  have hm : D.toSet.MapsTo Finset.card (D.image Finset.card) := fun _ hj =>
    mem_image_of_mem _ hj
  obtain ⟨K,hk⟩ := h.nonempty
  have hF := (Nat.cast_le.mpr (J_mono (h.active K hk))).trans (hs _ hk)
  have h₁ : ((D.image Finset.card).card : ℝ) ≤
      (LevelProduct.J F : ℝ) + WeightedPoset.mass H.weight Q + 1 := by
    exact_mod_cast h.level_count
  have h₂ : ((D.image Finset.card).card : ℝ) ≤ 2 * (L:ℝ)^(0.2:ℝ) := by
    have h₃ := hF.trans (Real.rpow_le_rpow_of_exponent_le hp
      (show (0.0005:ℝ) ≤ 0.2 by norm_num))
    linarith only [h₁,h₃,hr]
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  calc
    _ ≤ ∑ _t ∈ D.image Finset.card, (L:ℝ)^(0.0005:ℝ) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨J,hj,rfl⟩ := mem_image.mp ht
      have hsub : D.filter (fun K => K.card = J.card) ⊆ level H.carrier J.card := by
        intro K hK
        obtain ⟨hK,e⟩ := mem_filter.mp hK
        exact mem_level.mpr ⟨h.ideal hK,e⟩
      exact (Nat.cast_le.mpr ((card_le_card hsub).trans
        (level_card_le J.card_le_univ))).trans (hs J hj)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hpos.le _)).trans ?_
      rw [mul_assoc, ← Real.rpow_add hpos]
      norm_num

/-- The unused padding allowance more than suffices to discard a
    short product at an eligible scale. No projected test is needed. -/
theorem Chosen.discard (h : Chosen H B R F Q D)
    (hs : ∀ J ∈ D, (LevelProduct.J (U H.carrier J.card) : ℝ) ≤ (L:ℝ)^(0.0005:ℝ))
    (hl : 1 ≤ L) (hr : (WeightedPoset.mass H.weight Q : ℝ) + 1 ≤ (L:ℝ)^(0.2:ℝ))
    (X : Charges H) (hx : L = 2^(X.label i)) (hf : (L:ℝ)^(-0.001:ℝ) ≤ f)
    (hc : 2 ≤ c.C) (hpad : (L:ℝ)^(0.95:ℝ) ≤ X.fixed i) :
    (D.card : ℝ) ≤ c.C * f * X.item errorRate i := by
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hpos := zero_lt_one.trans_le hp
  have he : (L:ℝ)^(-0.008:ℝ) = decay errorRate (X.label i) := by
    rw [hx, show (-0.008:ℝ) = -errorRate by unfold errorRate; norm_num, dyadic_decay]
  rw [Charges.item, ← he]
  refine (h.small_count hs hl hr).trans ?_
  have hn := hpad.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (X.mass i)))
  have hfm : 0 ≤ f := (Real.rpow_nonneg hpos.le _).trans hf
  refine le_trans ?_ (mul_le_mul (mul_le_mul hc hf (by positivity) c.pos.le)
    (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity) (by positivity))
  rw [mul_assoc (2:ℝ), ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (by norm_num)

namespace Tested
variable (h : Tested H B R F Q D I G L a T P b w)
include h

theorem with_error {N : ℕ} (hn : N ≤ LevelProduct.J F)
    (hm : D.card ≤ N * (projected Q D).card) (hf : (L:ℝ)^(-0.001:ℝ) ≤ f)
    (X : Charges H) (hl : L = 2^(X.label i)) (hc : 12 ≤ c.C)
    (hx : G.base.n + G.pad ≤ 2 * (X.fixed i + X.mass i)) :
    (D.card : ℝ) ≤ c.C * f * X.item errorRate i +
      (N:ℝ) * ∑ j ∈ productSlots G H B Q D,
        (G.test j).mean P (maskSum T (supportZ H.weight F)) b := by
  have hfp : 0 ≤ f := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hf
  rw [add_comm]
  exact (h.windows hn hm hf).trans (add_le_add le_rfl (charge_error X hl hfp hc hx))

/-- Both unpadded cases use this same bound. -/
theorem unpadded (hf : (L:ℝ)^(-0.001:ℝ) ≤ f)
    (X : Charges H) (hl : L = 2^(X.label i)) (hc : 12 ≤ c.C)
    (hx : G.base.n + G.pad ≤ 2 * (X.fixed i + X.mass i))
    (p : Piece) (hp : p.F.H = persistent H F)
    (hs : p.slots = productSlots G H B Q D) (hw : p.W = G.test) :
    (D.card : ℝ) ≤ c.C * f * X.item errorRate i + p.tests P b T := by
  rw [Piece.tests, hp, supp_persistent, hs, hw]
  exact h.with_error le_rfl h.toChosen.count hf X hl hc hx

end Tested

/-- The clean estimate per site and a quantitative restriction on
    the loss from a large progression step. -/
def stepLoss (d r : ℕ) := max (1:ℝ) ((d:ℝ) / r)

theorem stepLoss_pos (d r : ℕ) : 0 < stepLoss d r :=
  zero_lt_one.trans_le (le_max_left _ _)

def stepFactor (θ : Params) (s c : Scale) (M E : ℝ) :=
  M * E * strongConst θ s * (2:ℝ)^(weightedRate θ * (c.critical:ℝ))

/-- The allowance E can absorb a bounded step loss for a central
    product or the saving in the number of noncentral assignments. -/
theorem Factor.step_saving (p : MaskInduction.Factor) {s : Scale}
    (hs : Stability θ s) (ht : 0 ∈ T) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {r : ℕ} (hc : (N : ℝ) * stepLoss p.d r ≤
      E * (p.H.size : ℝ) * (2:ℝ)^(rho θ / 4 * deficit p.H))
    (hj : (j:ℝ) ≤ (c.critical:ℝ) + 1000 * deficit p.H) :
    (N:ℝ) * (M * progCost θ p.l (maskSum T (supp p.H)).card * stepLoss p.d r) ≤
      stepFactor θ s c M E * decay (sigma θ) T.card * decay (weightedRate θ) j := by
  have he : (2:ℝ)^(rho θ / 4 * deficit p.H) *
      (2:ℝ)^(-(rho θ / 2) * deficit p.H) ≤
      (2:ℝ)^(weightedRate θ * (c.critical:ℝ)) * decay (weightedRate θ) j := by
    unfold decay weightedRate
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hj (rho_pos θ).le]
  let z := (maskSum T (supp p.H)).card
  let u := (2:ℝ)^(rho θ / 4 * deficit p.H)
  let v := (2:ℝ)^(-(rho θ / 2) * deficit p.H)
  have hu : 0 ≤ u := Real.rpow_nonneg (by norm_num) _
  have hpr : 0 ≤ progCost θ p.l z := Real.rpow_nonneg (by norm_num) _
  have hst : 0 ≤ strongConst θ s := Real.rpow_nonneg (by norm_num) _
  calc
    _ = ((N:ℝ) * stepLoss p.d r) * (M * progCost θ p.l z) := by unfold z; ring
    _ ≤ (E * (p.H.size : ℝ) * u) * (M * progCost θ p.l z) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hM hpr)
    _ = M * E * u * ((p.H.size : ℝ) * progCost θ p.l z) := by ring
    _ ≤ M * E * u * (strongConst θ s * decay (sigma θ) T.card * v) :=
      mul_le_mul_of_nonneg_left (p.long_saving hs ht) (by positivity)
    _ = M * E * strongConst θ s * decay (sigma θ) T.card * (u * v) := by ring
    _ ≤ M * E * strongConst θ s * decay (sigma θ) T.card *
        ((2:ℝ)^(weightedRate θ * (c.critical:ℝ)) * decay (weightedRate θ) j) :=
      mul_le_mul_of_nonneg_left he
        (mul_nonneg (by positivity) (decay_pos _ _).le)
    _ = _ := by unfold stepFactor; ring

/-- Sufficient conditions for charging the whole padded family of
    windows. The clean estimate is on individual fixed windows. -/
structure CleanTerms (p : MaskInduction.Factor) (θ : Params) (c s : Scale)
    (M E : ℝ) (T : Finset ℤ) (P : Profile) (b : Bool)
    (W : ℕ → Window) (S : Finset ℕ) (N r j : ℕ) : Prop where
  stability : Stability θ s
  zero : 0 ∈ T
  positive : 0 ≤ M
  allowance : 0 ≤ E
  large : 12 * stepFactor θ s c M E ≤ c.C
  count : (N:ℝ) * stepLoss p.d r ≤
    E * (p.H.size : ℝ) * (2:ℝ)^(rho θ / 4 * deficit p.H)
  higher : (j:ℝ) ≤ (c.critical:ℝ) + 1000 * deficit p.H
  clean : ∀ i ∈ S, (W i).mean P (maskSum T (supp p.H)) b ≤
    M * progCost θ p.l (maskSum T (supp p.H)).card * stepLoss p.d r * (W i).n

theorem CleanTerms.charge {p : MaskInduction.Factor} {s : Scale} {M E : ℝ} {S : Finset ℕ}
    {r : ℕ} {X : Charges H}
    (h : CleanTerms p θ c s M E T P b G.test S N r (X.label i))
    (hu : G.used S) (hx : G.base.n + G.pad ≤ 2 * (X.fixed i + X.mass i)) :
    (N:ℝ) * (∑ k ∈ S, (G.test k).mean P (maskSum T (supp p.H)) b) ≤
      c.C * decay (sigma θ) T.card * X.item (weightedRate θ) i := by
  have hs := p.step_saving h.stability h.zero h.positive h.allowance h.count h.higher
  have hp := h.positive
  have he := h.allowance
  have hp' : 0 ≤ stepFactor θ s c M E := by unfold stepFactor strongConst; positivity
  have hm : (∑ k ∈ S, ((G.test k).n : ℝ)) ≤ 12 * ((X.fixed i:ℝ) + X.mass i) := by
    have h₁ := hu.total.trans (Nat.mul_le_mul_left 6 hx)
    rw [← mul_assoc] at h₁
    exact_mod_cast h₁
  have hsum := sum_le_sum h.clean
  rw [← mul_sum] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  have hf := (decay_pos (sigma θ) T.card).le
  have hd := (decay_pos (weightedRate θ) (X.label i)).le
  refine (mul_le_mul hs hm (by positivity) (by positivity)).trans ?_
  rw [Charges.item]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.large hf) (mul_nonneg hd (by positivity)))
  exact le_of_eq (by ring)

/-- The padded price needs no call to the induction hypothesis. -/
theorem Tested.padded (h : Tested H B R F Q D I G L a T P b w)
    (hn : N ≤ LevelProduct.J F) (hm : D.card ≤ N * (projected Q D).card)
    (hf : (L:ℝ)^(-0.001:ℝ) ≤ decay (sigma θ) T.card)
    (X Y : Charges H) (hl : L = 2^(X.label i)) (hc : 12 ≤ c.C)
    (hx : G.base.n + G.pad ≤ 2 * (X.fixed i + X.mass i))
    (hy : G.base.n + G.pad ≤ 2 * (Y.fixed i + Y.mass i))
    {p : MaskInduction.Factor} (hp : p.H = persistent H F)
    {s : Scale} {M E : ℝ} {r : ℕ}
    (ht : CleanTerms p θ c s M E T P b G.test (productSlots G H B Q D) N r (Y.label i)) :
    (D.card : ℝ) ≤ c.C * decay (sigma θ) T.card *
      (X.item errorRate i + Y.item (weightedRate θ) i) := by
  have hw := ht.charge h.uses hy
  rw [hp, supp_persistent] at hw
  rw [mul_add]
  exact (h.with_error hn hm hf X hl hc hx).trans (add_le_add le_rfl hw)

#print axioms Chosen.discard
#print axioms Tested.unpadded
#print axioms Factor.step_saving
#print axioms CleanTerms.charge
#print axioms Tested.padded
end MaskInduction
