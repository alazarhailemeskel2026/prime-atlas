import CarrierCountMask

/-!
# Width moments with the translated pilot weight

The reference weight F makes every scale strictly above F^(1/1000)
clean whenever that index belongs to the tested band. Passing to the
first such scale and applying the finite tail estimate yields explicit
second-moment and square-root bounds. The exponent of F in the latter
bound is ν/1000.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter PilotTransfer
open scoped Classical
noncomputable section

variable {S : DefectSystem} {P : Profile} {c ν F : ℝ} {T : Finset ℤ}
  {l a u : ℤ} {m j N d : ℕ} {J : Finset ℕ}

def weightOffset (F : ℝ) : ℕ := ⌊logb 2 F / 1000⌋₊ + 1

theorem offset_upper (hf : 1 ≤ F) :
    dyadic (weightOffset F) ≤ 2 * F^((1:ℝ)/1000) := by
  have hp := zero_lt_one.trans_le hf
  have hl := logb_nonneg (by norm_num : (1:ℝ)<2) hf
  have hh := Nat.floor_le (show 0 ≤ logb 2 F / 1000 by positivity)
  unfold dyadic weightOffset
  rw [← logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
    logb_pow, logb_mul (by norm_num) (by positivity), logb_rpow_eq_mul_logb_of_pos hp,
    logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  push_cast
  linarith

theorem offset_strict (hj : weightOffset F ≤ j) :
    logb 2 F < ((1000*j:ℕ):ℝ) := by
  have h := Nat.lt_floor_add_one (logb 2 F / 1000)
  have h' : (weightOffset F:ℝ) ≤ (j:ℝ) := Nat.cast_le.mpr hj
  unfold weightOffset at h'
  push_cast at h' ⊢
  linarith

theorem clean_above_weight (hj : j ∈ J)
    (h : weightOffset (S.weight J P) ≤ j) : ¬S.elementary j P := by
  intro hf
  have hw := DefectSystem.weight_of_enlarged hj (DefectSystem.elementary_enlarged hf)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hw
  rw [logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at hl
  exact (offset_strict h).not_ge hl

theorem offset_scale (hf : 1 ≤ F) (hν : 0 < ν) (hν' : ν ≤ 1) (m : ℕ) :
    dyadic (m + weightOffset F) ^ ν ≤
      2 * dyadic m ^ ν * F^(ν/1000) := by
  have hp := zero_lt_one.trans_le hf
  have hadd : dyadic (m + weightOffset F) = dyadic m * dyadic (weightOffset F) :=
    pow_add _ _ _
  have h₂ : (2:ℝ)^ν ≤ 2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hν').trans_eq (rpow_one _)
  rw [hadd,mul_rpow (dyadic_pos _).le (dyadic_pos _).le]
  have he := rpow_le_rpow (dyadic_pos _).le (offset_upper hf) hν.le
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← rpow_mul hp.le,
    show (1:ℝ)/1000 * ν = ν/1000 by ring] at he
  have h' := mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right h₂ (by positivity))) (rpow_nonneg (dyadic_pos m).le ν)
  exact h'.trans_eq (by ring)

private theorem widthSecond_after_weight (hp : MaskParameters S c ν)
    (hs : ∀ j ≥ m, MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T) (hu : u ∈ sites l N)
    (hN : (N:ℝ) ≤ (dyadic m)^50) (hbox : N ≤ 2*S.R+1)
    (hJ : ∀ j, m ≤ j → j < S.index N → j ∈ J)
    {k : ℕ} (hmk : m ≤ k)
    (hwk : weightOffset (S.weight J (PilotTransfer.translate (u+a) P)) ≤ k) :
    widthSecond P T l N S.b ≤ 9 * (dyadic k ^ ν)^2 := by
  have hk : ∀ j ≥ k, MaskScale S.θ c (dyadic j) := fun j hj => hs j (hmk.trans hj)
  have hn : (N:ℝ) ≤ (dyadic k)^50 :=
    hN.trans (pow_le_pow_left₀ (dyadic_pos _).le (dyadic_mono hmk) _)
  refine widthSecond_center hp hk hP ha hu hn hbox ?_
  intro j hj hj'
  exact clean_above_weight (hJ j (hmk.trans hj) hj') (hwk.trans hj)

/-- The weighted second moment at an arbitrary dyadic starting scale. -/
theorem widthSecond_weighted (hp : MaskParameters S c ν)
    (hs : ∀ j ≥ m, MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T) (hu : u ∈ sites l N)
    (hN : (N:ℝ) ≤ (dyadic m)^50) (hbox : N ≤ 2*S.R+1)
    (hJ : ∀ j, m ≤ j → j < S.index N → j ∈ J) :
    widthSecond P T l N S.b ≤
      36 * ((dyadic m)^ν * (S.weight J (PilotTransfer.translate (u+a) P))^(ν/1000))^2 := by
  let F := S.weight J (PilotTransfer.translate (u+a) P)
  let k := m + weightOffset F
  have hmk : m ≤ k := Nat.le_add_right _ _
  refine (widthSecond_after_weight hp hs hP ha hu hN hbox hJ hmk (Nat.le_add_left _ _)).trans ?_
  have hf : 1 ≤ F := S.one_le_weight _ _
  have hbk := offset_scale hf hp.pos hp.width_le m
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rpow_nonneg (dyadic_pos _).le _) hbk 2) (by norm_num : (0:ℝ) ≤ 9)) ?_
  unfold F
  exact le_of_eq (by ring)

/-- Index of the first dyadic scale at least d. -/
def firstIndex (d : ℕ) := ⌈logb 2 (d:ℝ)⌉₊

theorem first_bounds (hd : 1 ≤ d) :
    (d:ℝ) ≤ dyadic (firstIndex d) ∧ dyadic (firstIndex d) ≤ 2 * d := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le hd'
  have h := logb_nonneg (by norm_num : (1:ℝ)<2) hd'
  unfold dyadic firstIndex
  constructor
  · rw [← logb_le_logb (by norm_num : (1:ℝ)<2) hp (by positivity),
      logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
    exact Nat.le_ceil _
  · rw [← logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
      logb_pow,logb_mul (by norm_num) hp.ne',logb_self_eq_one (by norm_num : (1:ℝ)<2),
      mul_one]
    linarith [Nat.ceil_lt_add_one h]

theorem eventually_input_scale (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) :
    ∀ᶠ d : ℕ in atTop, ∀ j ≥ firstIndex d, MaskScale θ c (dyadic j) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_maskScale θ hc hc')
  have ht : ∀ᶠ d : ℕ in atTop, b ≤ (d:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1,ht] with d hd h
  intro j hj
  exact hb _ (h.trans ((first_bounds hd).1.trans (dyadic_mono hj)))

theorem first_power (hd : 1 ≤ d) (hν : 0 < ν) (hν' : ν ≤ 1) :
    dyadic (firstIndex d) ^ ν ≤ 2 * (d:ℝ)^ν := by
  have h := rpow_le_rpow (dyadic_pos _).le (first_bounds hd).2 hν.le
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)] at h
  have he : (2:ℝ)^ν ≤ 2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hν').trans_eq (rpow_one _)
  exact h.trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem first_interval (hd : 1 ≤ d) (hn : N ≤ d^41) :
    (N:ℝ) ≤ dyadic (firstIndex d) ^ 50 := by
  have he : N ≤ d^50 := hn.trans (Nat.pow_le_pow_right hd (by decide))
  exact le_trans (by exact_mod_cast he) (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (first_bounds hd).1 _)

theorem band_contains {j₀ K : ℕ} (h₀ : j₀ ≤ firstIndex d) (hK : N ≤ K) :
    ∀ j, firstIndex d ≤ j → j < S.index N → j ∈ S.band j₀ K := by
  intro j hj hj'
  exact mem_Icc.mpr ⟨h₀.trans hj,hj'.le.trans
    (Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) S.ε_pos.le))⟩

/-- The full second-moment bound with an additive pilot weight. -/
theorem widthSecond_additive (hp : MaskParameters S c ν)
    (hs : ∀ j ≥ firstIndex d, MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T) (hu : u ∈ sites l N)
    (hd : 1 ≤ d) (hN : N ≤ d^41) (hbox : N ≤ 2*S.R+1)
    (hJ : ∀ j, firstIndex d ≤ j → j < S.index N → j ∈ J) :
    widthSecond P T l N S.b ≤
      36 * ((d:ℝ) + S.weight J (PilotTransfer.translate (u+a) P)^((1:ℝ)/1000))^(2*ν) := by
  let F := S.weight J (PilotTransfer.translate (u+a) P)
  let Y := (d:ℝ) + F^((1:ℝ)/1000)
  let k := max (firstIndex d) (weightOffset F)
  have hf : 1 ≤ F := S.one_le_weight _ _
  have hf' := zero_lt_one.trans_le hf
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hk : dyadic k ≤ 2 * Y := by
    unfold k Y
    rcases le_total (firstIndex d) (weightOffset F) with h | h
    · rw [max_eq_right h]
      linarith [offset_upper hf,Nat.cast_nonneg (α := ℝ) d]
    · rw [max_eq_left h]
      linarith [(first_bounds hd).2,rpow_pos_of_pos hf' ((1:ℝ)/1000)]
  have h₂ : (2:ℝ)^ν ≤ 2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.width_le).trans_eq (rpow_one _)
  have hb : dyadic k ^ ν ≤ 2 * Y^ν := by
    refine (rpow_le_rpow (dyadic_pos k).le hk hp.pos.le).trans ?_
    rw [mul_rpow (by norm_num) hy]
    exact mul_le_mul_of_nonneg_right h₂ (rpow_nonneg hy _)
  have h := widthSecond_after_weight hp hs hP ha hu (first_interval hd hN) hbox hJ
    (show firstIndex d ≤ k from le_max_left _ _) (le_max_right _ _)
  change widthSecond P T l N S.b ≤ 36 * Y^(2*ν)
  refine h.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rpow_nonneg (dyadic_pos _).le _) hb 2) (by norm_num : (0:ℝ) ≤ 9)).trans ?_)
  rw [show (2:ℝ)*ν = ν*((2:ℕ):ℝ) by push_cast; ring, rpow_mul_natCast hy]
  exact le_of_eq (by ring)

/-- Clean square-root bound with uniform constant, at the input scale d. -/
theorem width_clean (hp : MaskParameters S c ν)
    (hs : ∀ j ≥ firstIndex d, MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T) (hu : u ∈ sites l N)
    (hd : 1 ≤ d) (hN : N ≤ d^41) (hbox : N ≤ 2*S.R+1)
    (hJ : ∀ j, firstIndex d ≤ j → j < S.index N → j ∈ J)
    (hclean : S.Clean J d (PilotTransfer.translate (u+a) P)) :
    √(widthSecond P T l N S.b) ≤ 6 * (d:ℝ)^ν := by
  have hd' : d ≤ 2^firstIndex d := by
    have h := (first_bounds hd).1
    unfold dyadic at h
    exact_mod_cast h
  have h := widthSecond_clean hp hs hP ha hu (first_interval hd hN) hbox hJ hd' hclean
  let t := dyadic (firstIndex d) ^ ν
  have ht : 0 ≤ t := rpow_nonneg (dyadic_pos _).le _
  have hsq : widthSecond P T l N S.b ≤ (3*t)^2 := by
    exact h.trans_eq (by unfold t; ring)
  have hu' := sqrt_le_sqrt hsq
  rw [sqrt_sq (by positivity : 0 ≤ 3*t)] at hu'
  exact hu'.trans ((mul_le_mul_of_nonneg_left (first_power hd hp.pos hp.width_le)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

/-- General square-root bound at scale d, retaining the reference weight. -/
theorem width_weighted (hp : MaskParameters S c ν)
    (hs : ∀ j ≥ firstIndex d, MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T) (hu : u ∈ sites l N)
    (hd : 1 ≤ d) (hN : N ≤ d^41) (hbox : N ≤ 2*S.R+1)
    (hJ : ∀ j, firstIndex d ≤ j → j < S.index N → j ∈ J) :
    √(widthSecond P T l N S.b) ≤
      12 * (d:ℝ)^ν * S.weight J (PilotTransfer.translate (u+a) P) ^ (ν/1000) := by
  have h := widthSecond_weighted hp hs hP ha hu (first_interval hd hN) hbox hJ
  let t := dyadic (firstIndex d) ^ ν
  let v := S.weight J (PilotTransfer.translate (u+a) P) ^ (ν/1000)
  have ht : 0 ≤ t := rpow_nonneg (dyadic_pos _).le _
  have hv : 0 ≤ v := rpow_nonneg (zero_le_one.trans (S.one_le_weight _ _)) _
  have hsq : widthSecond P T l N S.b ≤ (6*(t*v))^2 := by
    exact h.trans_eq (by unfold t v; ring)
  have hu' := sqrt_le_sqrt hsq
  rw [sqrt_sq (by positivity : 0 ≤ 6*(t*v))] at hu'
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (first_power hd hp.pos hp.width_le) hv)
    (by norm_num : (0:ℝ) ≤ 6)
  exact hu'.trans (hh.trans_eq (by unfold v; ring))

end
end CarrierCount

#print axioms CarrierCount.eventually_input_scale
#print axioms CarrierCount.widthSecond_weighted
#print axioms CarrierCount.widthSecond_additive
#print axioms CarrierCount.width_clean
#print axioms CarrierCount.width_weighted