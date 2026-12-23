import CarrierCount
import CarrierCountSecond

/-!
# From local exclusion to dyadic width tails

For a fixed nonempty interval, one reference shift and one clean center
in the interval suffice for the width estimate. The second-moment bound
uses tests from the starting dyadic index through the index of the
interval length. The scale threshold is uniform in the translate,
the finite box, the law, the color and the mask.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter PilotTransfer
open scoped Classical
noncomputable section

/-- Numerical requirements at one scale. -/
structure MaskScale (θ : Params) (c B : ℝ) : Prop where
  large : 2 ≤ B
  tests : LocalScale B c θ
  width : WidthScale (localX B) (rectangleSize (localX B) (1-θ.p)) (2*c)

/-- The parameter choices of the local width bound. -/
structure MaskParameters (S : DefectSystem) (c ν : ℝ) : Prop where
  c_pos : 0 < c
  c_small : c ≤ 1/2
  c_width : 20000*c ≤ ν
  width_le : ν ≤ 1
  pilot_small : S.ε ≤ c/4
  cost_pos : 0 < S.A
  cost : 20 ≤ S.A*c

variable {S : DefectSystem} {P : Profile} {c ν B : ℝ} {T D : Finset ℤ}
  {l a u : ℤ} {m j N : ℕ} {b : Bool} {J : Finset ℕ} {θ : Params}

theorem MaskParameters.pos (h : MaskParameters S c ν) : 0 < ν := by
  linarith [h.c_pos,h.c_width]

theorem MaskParameters.eps (h : MaskParameters S c ν) : S.ε ≤ ν := by
  linarith [h.c_pos,h.c_width,h.pilot_small]

theorem eventually_maskScale (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) :
    ∀ᶠ B : ℝ in atTop, MaskScale θ c B := by
  filter_upwards [eventually_ge_atTop 2,eventually_localScale θ hc,
    local_width_scale θ hc hc'] with B hB hs hw
  exact ⟨hB,hs,hw⟩

theorem eventually_maskScale_all (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ j ≥ m, MaskScale θ c (dyadic j) := by
  have hd : Tendsto dyadic atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hd.eventually (eventually_maskScale θ hc hc'))
  filter_upwards [eventually_ge_atTop m] with m' hm'
  exact fun j hj => hm j (hm'.trans hj)

/-- The tested interval fits within the defect radius of any one of
its sites. -/
theorem same_interval (hu : u ∈ sites l N) (hN : (N:ℝ) ≤ (dyadic j)^50) :
    ∀ x ∈ sites (l+a) N, |x-(u+a)| ≤ (2:ℤ)^(100*j) := by
  intro x hx
  rw [mem_sites] at hu hx
  have hd : |x-(u+a)| ≤ (N:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  have hn : (N:ℝ) ≤ (2:ℝ)^(100*j) := by
    refine hN.trans ?_
    unfold dyadic
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact hd.trans (by exact_mod_cast hn)

theorem Controls.maskWidth {w : Signs} (ha : a ∈ T) (hB : 0 ≤ B)
    (h : Controls (retained (sites l N) a b w) B) :
    (PilotTransfer.maskWidth T l N b w:ℝ) ≤ B := by
  have hw : PilotTransfer.maskWidth T l N b w ≤ ⌊B⌋₊ := by
    refine maskWidth_le_iff.mpr ?_
    intro K hk
    obtain ⟨hw,hb⟩ := h K (available_mask ha hk)
    exact hw.trans (Nat.le_floor hb)
  exact (Nat.cast_le.mpr hw).trans (Nat.floor_le hB)

theorem Controls.capped {w : Signs} {cap : ℝ} (ha : a ∈ T)
    (h : Controls (retained (sites l N) a b w) B) (hcap : 0 ≤ cap) (hb : B ≤ cap) :
    cappedMax T l N b hcap w = maskMax T l N b w := by
  apply cappedMax_eq_maskMax hcap
  intro K hk
  obtain ⟨hw,hsize⟩ := h K (available_mask ha hk)
  exact (Nat.cast_le.mpr hw).trans (hsize.trans hb)

/-- The exact failure estimate at one clean dyadic scale. -/
theorem mask_tail (hp : MaskParameters S c ν) (hs : MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T) (hu : u ∈ sites l N)
    (hN : (N:ℝ) ≤ (dyadic j)^50) (hbox : N ≤ 2*S.R+1)
    (hclean : ¬ S.elementary j (PilotTransfer.translate (u+a) P)) :
    siteProb P (maskSites T l N) (fun w =>
      dyadic j ^ ν < (maskWidth T l N S.b w:ℝ)) ≤ (dyadic j)^(-250:ℝ) := by
  have hpilot : LocalPilot S.ε S.A S.θ S.b P (l+a) N (localLength (dyadic j) c) :=
    LocalPilot.of_center hs.tests hp.pilot_small le_rfl
      (le_mul_of_one_le_left (dyadic_pos j).le (by norm_num)) hN hbox
      (same_interval hu hN) hclean
  have hf := local_failure_bound hs.tests hN
    (fun _ hx => mem_maskSites hx ha) hP S.ε_pos hp.pilot_small hp.cost_pos hp.cost hpilot
  have hz (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨S.θ.p_pos.le.trans (hP z).1,(hP z).2.trans (sub_le_self _ S.θ.p_pos.le)⟩
  refine le_trans (siteProb_mono hz (F := fun w =>
    localFailure (dyadic j) c S.θ (retained (sites l N) a S.b w)) ?_) hf
  intro w hbad
  by_contra hg
  have hw := local_controls hs.large hp.c_pos hp.c_width hs.width hg
  exact hbad.not_ge (hw.maskWidth ha (rpow_nonneg (dyadic_pos _).le _))

theorem dyadic_mono (h : m ≤ j) : dyadic m ≤ dyadic j :=
  pow_le_pow_right₀ (by norm_num) h

/-- A finite upper index covering all relevant scales. -/
theorem top_cover (hp : MaskParameters S c ν) (m N : ℕ) :
    (N:ℝ) ≤ (max m (S.index N):ℕ) * ν := by
  refine (S.index_lower N).trans ?_
  rw [mul_comm S.ε]
  exact mul_le_mul (Nat.cast_le.mpr (le_max_right _ _)) hp.eps S.ε_pos.le (by positivity)

/-- A clean reference at all scales that can matter suffices. -/
theorem widthSecond_center (hp : MaskParameters S c ν)
    (hs : ∀ j ≥ m, MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T) (hu : u ∈ sites l N)
    (hN : (N:ℝ) ≤ (dyadic m)^50) (hbox : N ≤ 2*S.R+1)
    (hclean : ∀ j, m ≤ j → j < S.index N →
      ¬ S.elementary j (PilotTransfer.translate (u+a) P)) :
    widthSecond P T l N S.b ≤ 9 * (dyadic m ^ ν)^2 := by
  have hz (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨S.θ.p_pos.le.trans (hP z).1,(hP z).2.trans (sub_le_self _ S.θ.p_pos.le)⟩
  refine widthSecond_of_tails hz hp.pos hp.width_le (le_max_left _ _) (top_cover hp m N) ?_
  intro j hj hj'
  exact mask_tail hp (hs j hj) hP ha hu
    (hN.trans (pow_le_pow_left₀ (dyadic_pos m).le (dyadic_mono hj) _)) hbox
    (hclean j hj (by omega))

theorem widthSecond_clean {d : ℕ} (hp : MaskParameters S c ν)
    (hs : ∀ j ≥ m, MaskScale S.θ c (dyadic j))
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T) (hu : u ∈ sites l N)
    (hN : (N:ℝ) ≤ (dyadic m)^50) (hbox : N ≤ 2*S.R+1)
    (hJ : ∀ j, m ≤ j → j < S.index N → j ∈ J)
    (hd : d ≤ 2^m) (hclean : S.Clean J d (PilotTransfer.translate (u+a) P)) :
    widthSecond P T l N S.b ≤ 9 * (dyadic m ^ ν)^2 := by
  refine widthSecond_center hp hs hP ha hu hN hbox ?_
  intro j hj hj'
  exact hclean j (hJ j hj hj') (hd.trans (Nat.pow_le_pow_right (by decide) hj))

end
end CarrierCount

#print axioms CarrierCount.Controls.capped
#print axioms CarrierCount.mask_tail
#print axioms CarrierCount.widthSecond_center
#print axioms CarrierCount.widthSecond_clean