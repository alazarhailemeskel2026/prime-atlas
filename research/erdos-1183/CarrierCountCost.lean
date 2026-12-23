import CarrierCountWeighted
import CarrierCountCostArithmetic

/-!
# Expected masked maxima on short intervals

This combines the local width moments and the per-rank cost estimates
for a progression mask or a general mask. With a small cost or a
non-clean interval the answer is bounded by the sum of reference
weights times the cost. With a small cost and a clean interval the
sum of weights can be replaced by the number of sites.
-/

set_option autoImplicit false
namespace CarrierCount
open Real Finset PilotTransfer
open scoped Classical
noncomputable section

variable {S : DefectSystem} {P : Profile} {c ν w A : ℝ} {T : Finset ℤ}
  {l a u : ℤ} {k N d j₀ : ℕ} {J : Finset ℕ}

/-- The two per-rank estimates needed by the short-interval argument. -/
structure CostInput (S : DefectSystem) (P : Profile) (J : Finset ℕ) (T : Finset ℤ)
    (a : ℤ) (d : ℕ) (A w : ℝ) : Prop where
  coeff : 0 ≤ A
  cost : 0 ≤ w
  cost_le : w ≤ 1
  general : ∀ x, maskProduct P T S.b x ≤ A * w^8 * (d:ℝ)^(8*S.ε) *
    S.weight J (PilotTransfer.translate (x+a) P)^(0.1:ℝ)
  clean : ∀ x, S.Clean J d (PilotTransfer.translate (x+a) P) →
    maskProduct P T S.b x ≤ A * w^8 * (d:ℝ)^(8*S.ε)

theorem CostInput.run (hA : 8 ≤ S.A) (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p)
    (h : MaskInduction.Run T k a d) (hk : 0 < k)
    (hsp : apSpan d k ≤ 2*S.R+1) (hJ : j₀ ≤ S.index k → S.index k ∈ J) :
    CostInput S P J T a d (S.coefficient j₀) (MaskInduction.progCost S.θ k T.card) := by
  refine ⟨zero_le_one.trans (S.coefficient_ge_one _),?_,?_,?_,?_⟩
  · unfold MaskInduction.progCost
    positivity
  · exact (MaskInduction.prog_simple _ _ _).trans
      (MaskInduction.decay_le_one (MaskInduction.sigma_pos _).le _)
  · exact DefectSystem.mask_cost hA hP h hk le_rfl hsp hJ
  · exact fun _ hc => DefectSystem.mask_cost_clean hA hP h hk le_rfl hsp hJ hc

theorem CostInput.general_mask (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p)
    (hd : 1 ≤ d) (J : Finset ℕ) (T : Finset ℤ) (a : ℤ) :
    CostInput S P J T a d 1 (MaskInduction.decay (MaskInduction.sigma S.θ) T.card) := by
  let f := MaskInduction.decay (MaskInduction.sigma S.θ) T.card
  have hp : 0 < f := MaskInduction.decay_pos _ _
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hbase (x : ℤ) : maskProduct P T S.b x ≤ 1 * f^8 * (d:ℝ)^(8*S.ε) := by
    rw [one_mul]
    have he := one_le_rpow hd' (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) S.ε_pos.le)
    exact (maskProduct_decay hP T S.b x).trans
      (le_mul_of_one_le_right (pow_nonneg hp.le 8) he)
  refine ⟨zero_le_one,hp.le,MaskInduction.decay_le_one (MaskInduction.sigma_pos _).le _,
    ?_,fun x _ => hbase x⟩
  intro x
  exact (hbase x).trans (le_mul_of_one_le_right (by positivity)
    (one_le_rpow (S.one_le_weight _ _) (by norm_num)))

/-- Common hypotheses for both cost models. Only a finite band of pilot
tests is required. The numerical scale condition is eventually automatic. -/
structure ShortWindow (S : DefectSystem) (c ν : ℝ) (P : Profile) (J : Finset ℕ)
    (T : Finset ℤ) (a : ℤ) (N d : ℕ) : Prop where
  params : MaskParameters S c ν
  scale : ∀ j ≥ firstIndex d, MaskScale S.θ c (dyadic j)
  profile : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p
  reference : a ∈ T
  positive : 1 ≤ d
  length : N ≤ d^41
  box : N ≤ 2*S.R+1
  band : ∀ j, firstIndex d ≤ j → j < S.index N → j ∈ J
  exponent : ν + 4*S.ε ≤ 0.003

/-- Build the hypotheses on the finite band used in the transfer.
The scale premise holds for all large d by eventually_input_scale. -/
theorem ShortWindow.of_band {K : ℕ} (hp : MaskParameters S c ν)
    (hv : ν ≤ 0.001) (hs : ∀ j ≥ firstIndex d, MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T)
    (hd : 1 ≤ d) (hN : N ≤ d^41) (hbox : N ≤ 2*S.R+1)
    (h₀ : j₀ ≤ firstIndex d) (hK : N ≤ K) :
    ShortWindow S c ν P (S.band j₀ K) T a N d := by
  refine ⟨hp,hs,hP,ha,hd,hN,hbox,band_contains h₀ hK,?_⟩
  linarith [hp.c_width,hp.pilot_small]

variable (H : ShortWindow S c ν P J T a N d) (h : CostInput S P J T a d A w)

private theorem moved_mem (hu : u ∈ sites l N) (a : ℤ) : u+a ∈ sites (l+a) N := by
  rw [mem_sites] at hu ⊢
  omega

include H h in
theorem ShortWindow.weighted_estimate
    (hcase : w ≤ (d:ℝ)^(-0.001:ℝ) ∨ ¬S.CleanOn J d (l+a) N P) :
    maskMean P T l N S.b ≤
      12 * √A * w * ∑ u ∈ sites l N, S.weight J (PilotTransfer.translate (u+a) P) := by
  have hz (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨S.θ.p_pos.le.trans (H.profile z).1,(H.profile z).2.trans (sub_le_self _ S.θ.p_pos.le)⟩
  rw [mul_sum]
  refine (maskMean_le_width hz _ _ _ _).trans (sum_le_sum ?_)
  intro x hx
  have hs : w ≤ (d:ℝ)^(-0.001:ℝ) ∨
      (d:ℝ)^1000 ≤ S.weight J (PilotTransfer.translate (x+a) P) := by
    rcases hcase with hsmall | hnot
    · exact .inl hsmall
    · have hlen := H.length.trans (Nat.pow_le_pow_right H.positive (by decide : 41 ≤ 100))
      exact .inr (DefectSystem.weight_of_not_clean hnot hlen (moved_mem hx a))
  exact site_cost h.coeff (by exact_mod_cast H.positive) (S.one_le_weight _ _)
    h.cost h.cost_le H.exponent H.params.width_le hs
    (width_weighted H.params H.scale H.profile H.reference hx H.positive H.length H.box H.band)
    (h.general x)

include H h in
theorem ShortWindow.clean_estimate (hsmall : w ≤ (d:ℝ)^(-0.001:ℝ))
    (hclean : S.CleanOn J d (l+a) N P) :
    maskMean P T l N S.b ≤ 12 * √A * w * N := by
  have hz (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨S.θ.p_pos.le.trans (H.profile z).1,(H.profile z).2.trans (sub_le_self _ S.θ.p_pos.le)⟩
  refine (maskMean_le_width hz _ _ _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ sites l N, 12 * √A * w := by
      apply sum_le_sum
      intro x hx
      have hc := hclean (x+a) (moved_mem hx a)
      have hw := width_clean H.params H.scale H.profile H.reference hx
        H.positive H.length H.box H.band hc
      have hw' : √(widthSecond P T l N S.b) ≤ 12 * (d:ℝ)^ν * (1:ℝ)^(ν/1000) := by
        rw [one_rpow,mul_one]
        exact hw.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      have hm := site_cost h.coeff (by exact_mod_cast H.positive) le_rfl
        h.cost h.cost_le H.exponent H.params.width_le (.inl hsmall) hw'
        (by simpa using h.clean x hc : maskProduct P T S.b x ≤
          A*w^8*(d:ℝ)^(8*S.ε)*(1:ℝ)^(0.1:ℝ))
      simpa using hm
    _ = _ := by rw [sum_const,nsmul_eq_mul,sites_card,mul_comm]

/-- In the notation of the mask induction, any majorant G of the
reference weight on the translated interval may be used. -/
theorem ShortWindow.majorized_estimate {I : MaskInduction.Window} {G : ℤ → ℝ}
    (hw : ShortWindow S c ν P J T a I.n d) (hcost : CostInput S P J T a d A w)
    (hcase : w ≤ (d:ℝ)^(-0.001:ℝ) ∨ ¬S.CleanOn J d (I.l+a) I.n P)
    (hg : ∀ z ∈ (I.move a).points, S.weight J (PilotTransfer.translate z P) ≤ G z) :
    maskMean P T I.l I.n S.b ≤ 12 * √A * w * (I.move a).weight G := by
  have hc : 0 ≤ 12 * √A * w := mul_nonneg (by positivity) hcost.cost
  refine (hw.weighted_estimate hcost hcase).trans (mul_le_mul_of_nonneg_left ?_ hc)
  calc
    _ ≤ ∑ x ∈ I.points, G (x+a) :=
      sum_le_sum fun x hx => hg _ (moved_mem hx a)
    _ = _ := by
      unfold MaskInduction.Window.weight
      refine sum_bij (fun x _ => x+a) (fun _ hx => moved_mem hx a)
        (fun _ _ _ _ he => add_right_cancel he) ?_ (fun _ _ => rfl)
      exact fun z hz => ⟨z-a, MaskInduction.Window.mem_move.mp hz, sub_add_cancel _ _⟩

end
end CarrierCount

#print axioms CarrierCount.CostInput.run
#print axioms CarrierCount.CostInput.general_mask
#print axioms CarrierCount.ShortWindow.weighted_estimate
#print axioms CarrierCount.ShortWindow.clean_estimate
#print axioms CarrierCount.ShortWindow.majorized_estimate