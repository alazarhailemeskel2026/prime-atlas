import MaskInductionBounded
import MaskInductionEvent
import SumsetModerateShort

/-!
# Reduction to the clean, nonsmall progression estimate

The bounded-step, small-weight and nonclean cases use the previously
verified rank probabilities and local width estimates. This reduction
keeps a single finite band of pilot tests and a common coefficient for
every step. A majorant at the specified first term suffices.
-/

set_option autoImplicit false
open Finset PilotTransfer CarrierCount Real Filter
open scoped Classical
noncomputable section

namespace MaskInduction

variable {A : DefectSystem} {Λ : Finset ℕ} {P : Profile}
    {K d₀ d j₀ k : ℕ} {C c ν : ℝ} {g : ℤ → ℝ}
    {T : Finset ℤ} {I : Window} {a : ℤ}

def shortCost (d₀ : ℕ) (u C : ℝ) :=
  max C (max (boundedCost d₀ u) (12 * Real.sqrt u))

/-- Sufficient local scales. Both requirements hold for all sufficiently
large d, independently of the finite pilot box. -/
def Ready (θ : Params) (c : ℝ) (j₀ d₀ : ℕ) :=
  ∀ d : ℕ, d₀ < d → j₀ ≤ firstIndex d ∧
    ∀ j ≥ firstIndex d, MaskScale θ c (dyadic j)

theorem eventually_ready (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) (j₀ : ℕ) :
    ∀ᶠ d₀ : ℕ in atTop, Ready θ c j₀ d₀ := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp (eventually_input_scale θ hc hc')
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (2^j₀)] with m hm hm'
  intro d hd
  refine ⟨?_,hD _ (hm.trans hd.le)⟩
  have hle := (first_bounds (show 1 ≤ d by omega)).1
  by_contra! ht
  have h₁ : dyadic (firstIndex d) < (d:ℝ) := by
    unfold dyadic
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) ht).trans_le
      (hm'.trans hd.le)
  exact hle.not_gt h₁

theorem run_span (hr : Run T k a d) :
    k ≤ apSpan d k := by
  have hh := Nat.le_mul_of_pos_right (k-1) hr.1
  unfold apSpan
  omega

private theorem absorb_step {v m t : ℝ} {n : ℕ}
    (h : m ≤ C) (hm : 0 ≤ m) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    m * v * t ≤ C * v * stepLoss d n * t := by
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h hv).trans (le_mul_of_one_le_right
      (mul_nonneg (hm.trans h) hv) (le_max_left _ _))) ht


theorem CleanLarge.moderate
    (h : CleanLarge A (A.band j₀ (2*A.R+1)) P K d₀ C) (hC : 0 ≤ C)
    (hK : 0 < K) (hp : MaskParameters A c ν) (hv : ν ≤ 0.001)
    (hs : Ready A.θ c j₀ d₀)
    (hP : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p)
    (hg : ∀ z, A.weight (A.band j₀ (2*A.R+1)) (translate z P) ≤ g z) :
    Moderate A (A.band j₀ (2*A.R+1)) P K d₀ (shortCost d₀ (A.coefficient j₀) C) g := by
  let Λ := A.band j₀ (2*A.R+1)
  let u := A.coefficient j₀
  let C' := shortCost d₀ u C
  have hu : 0 ≤ u := zero_le_one.trans (A.coefficient_ge_one _)
  have h₁ : C ≤ C' := le_max_left _ _
  have h₂ : boundedCost d₀ u ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 12 * Real.sqrt u ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have h₄ : 0 ≤ boundedCost d₀ u := by unfold boundedCost; positivity
  have h₅ : 0 ≤ 12 * Real.sqrt u := by positivity
  have hg₁ : ∀ z, 1 ≤ g z := fun z => (A.one_le_weight _ _).trans (hg z)
  have hA : 8 ≤ A.A := by
    linarith only [hp.cost, hp.cost_pos, mul_le_mul_of_nonneg_left hp.c_small hp.cost_pos.le]
  intro T a d k I hr hk hn hl hb hsp hbox
  let v := progCost A.θ k T.card
  have hk₁ := hK.trans_le hk
  have hcost : CostInput A P Λ T a d u v :=
    CostInput.run hA hP hr hk₁ hsp (DefectSystem.band_covers ((run_span hr).trans hsp))
  have hgw := Window.weight_nonneg hg₁ (I.move a)
  rcases le_or_gt d d₀ with hd|hd
  · rw [max_eq_left hd] at hl
    exact ⟨(Bounded.weighted hcost hP hr.1 hd hl hg).trans
      (absorb_step h₂ h₄ hcost.cost hgw),fun he =>
      (Bounded.clean hcost hP hr.1 hd hl he).trans
        (absorb_step h₂ h₄ hcost.cost (Nat.cast_nonneg _))⟩

  rw [max_eq_right hd.le] at hl
  have hw : ShortWindow A c ν P Λ T a I.n d :=
    ShortWindow.of_band hp hv (hs d hd).2 hP (hr.first hk₁) hr.1 hl hb (hs d hd).1 hb
  have hcheap (hcase : v ≤ (d:ℝ)^(-0.001:ℝ) ∨ ¬ A.CleanOn Λ d (I.l+a) I.n P) :
      I.mean P T A.b ≤ C' * v * stepLoss d I.n * (I.move a).weight g := by
    exact (ShortWindow.majorized_estimate (I := I) hw hcost hcase (fun z _ => hg z)).trans
      (absorb_step h₃ h₅ hcost.cost hgw)
  rcases le_or_gt v ((d:ℝ)^(-0.001:ℝ)) with hv|hv
  · exact ⟨hcheap (.inl hv),fun he =>
      (hw.clean_estimate hcost hv he).trans
        (absorb_step h₃ h₅ hcost.cost (Nat.cast_nonneg _))⟩
  by_cases he : A.CleanOn Λ d (I.l+a) I.n P
  · have h₆ := h T a d k I hr hk hd hn hl hb hsp hbox hv he
    have h₇ : I.mean P T A.b ≤ C' * v * stepLoss d I.n * I.n :=
      h₆.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₁ hcost.cost) (stepLoss_pos _ _).le)
        (Nat.cast_nonneg _))
    exact ⟨h₇.trans (mul_le_mul_of_nonneg_left (Window.length_le hg₁ (I.move a))
      (mul_nonneg (mul_nonneg (hC.trans h₁) hcost.cost) (stepLoss_pos _ _).le)),
      fun _ => h₇⟩
  exact ⟨hcheap (.inr he),fun hh => (he hh).elim⟩

end MaskInduction
end

/-!
# Simultaneous success at a moderate step

A single local carrier event controls both the singleton-reference
width on the expanded interval and the active ideal counts of every
admissible candidate on the original one. The pilot is used at the
first dyadic scale above the step. A separate event covers all
simultaneous mask deviations. Both are measured on a common finite
domain containing the original mask.
-/

set_option autoImplicit false
open Finset PilotTransfer CarrierCount Real Filter
open scoped Classical
noncomputable section

namespace MaskInduction
namespace Success

variable {A : DefectSystem} {Λ : Finset ℕ} {P : Profile} {T : Finset ℤ}
    {d : ℕ} {a : ℤ} {c ν : ℝ} {I : Window} {w : Signs} {b : Bool}
    {H : Candidate} {D : Finset ℤ}

def expanded (I : Window) (d : ℕ) : Window :=
  ⟨I.l - ((d^42:ℕ):ℤ),I.n+2*d^42⟩

def domain (I : Window) (d : ℕ) (T : Finset ℤ) (a : ℤ) :=
  (maskSites T I.l I.n ∪ simultaneousSites (d:ℝ) T I.l) ∪
    (expanded I d).points.image (fun x => x+a)

theorem mask_subset (I : Window) (d : ℕ) (T : Finset ℤ) (a : ℤ) :
    maskSites T I.l I.n ⊆ domain I d T a :=
  subset_union_left.trans subset_union_left

theorem inside : I.points ⊆ (expanded I d).points := by
  intro x hx
  rw [Window.mem_points] at hx ⊢
  unfold expanded
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

theorem size (hd : 2 ≤ d) (hn : I.n ≤ d^41) : (expanded I d).n ≤ d^50 := by
  have hp : 0 < d := by omega
  have h₁ := hn.trans (Nat.pow_le_pow_right hp (by decide : 41 ≤ 42))
  have h₂ : 3 ≤ d^8 := by
    exact le_trans (by decide : 3 ≤ 2^8) (Nat.pow_le_pow_left hd _)
  change I.n+2*d^42 ≤ d^50
  calc
    _ ≤ d^42*3 := by omega
    _ ≤ d^42*d^8 := Nat.mul_le_mul_left _ h₂
    _ = _ := (pow_add d 42 8).symm


def Failure (A : DefectSystem) (I : Window) (a : ℤ) (d : ℕ) (c : ℝ) (w : Signs) :=
  localFailure (d:ℝ) c A.θ (retained (expanded I d).points a A.b w)

theorem central_test (hp : MaskParameters A c ν) (hs : MaskScale A.θ c (d:ℝ))
    (hP : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p)
    (hd : 2 ≤ d) (hn : 0 < I.n) (hl : I.n ≤ d^41) (hb : d^100 ≤ A.R)
    (hj : firstIndex d ∈ Λ)
    (hc : A.CleanOn Λ d (I.l+a) I.n P) (T : Finset ℤ) :
    siteProb P (domain I d T a) (Failure A I a d c) ≤ (d:ℝ)^(-250:ℝ) := by
  have hd' : 1 ≤ d := by omega
  have he : d ≤ 2^firstIndex d := by
    have ht := (first_bounds hd').1
    unfold dyadic at ht
    exact_mod_cast ht
  have hx : I.l+a ∈ sites (I.l+a) I.n := mem_sites.mpr ⟨le_rfl,by omega⟩
  have hclean := hc _ hx _ hj he
  let J := expanded I d
  have h₁ : (J.n:ℝ) ≤ (d:ℝ)^50 := by exact_mod_cast size hd hl
  have h₂ : J.n ≤ d^100 := (size hd hl).trans
    (Nat.pow_le_pow_right hd' (by decide))
  have h₃ : J.n ≤ 2*A.R+1 := by omega
  have h₄ (z : ℤ) (hz : z ∈ sites (J.l+a) J.n) :
      |z - (I.l+a)| ≤ (2:ℤ)^(100*firstIndex d) := by
    have hm : J.n ≤ 2^(100*firstIndex d) := by
      rw [Nat.mul_comm, pow_mul]
      exact h₂.trans (Nat.pow_le_pow_left he 100)
    have hu := Window.mem_points.mp
      (inside (I := I) (d := d) (Window.mem_points.mpr ⟨le_rfl,by omega⟩) :
        I.l ∈ J.points)
    change J.l ≤ I.l ∧ I.l < J.l + J.n at hu
    obtain ⟨hz₁,hz₂⟩ := mem_sites.mp hz
    refine le_trans (show |z - (I.l+a)| ≤ (J.n:ℤ) by rw [abs_le]; omega) ?_
    exact_mod_cast hm
  have htest := LocalPilot.of_center hs.tests hp.pilot_small
    (first_bounds hd').1 (first_bounds hd').2 h₁ h₃ h₄ hclean
  exact local_failure_bound hs.tests h₁
    (fun x hx => mem_union_right _ (mem_image_of_mem _ hx)) hP A.ε_pos
    hp.pilot_small hp.cost_pos hp.cost htest


theorem active_all (hp : MaskParameters A c ν) (hv : ν ≤ 1/10^10)
    (hs : MaskScale A.θ c (d:ℝ)) (ha : a ∈ T)
    (hf : ¬ Failure A I a d c w)
    (hH : H.Admissible I.l I.n (masked T A.b w)) :
    ∀ t ≤ Fintype.card H.carrier,
      (LevelProduct.J (WeightedLevel.U H.carrier t):ℝ) ≤ (d:ℝ)^(1/10^10:ℝ) := by
  have hc := local_controls hs.large hp.c_pos hp.c_width hs.width hf
  have he : H.Admissible (expanded I d).l (expanded I d).n (masked T A.b w) := by
    intro K hK
    obtain ⟨hl,hu,hm⟩ := hH K hK
    have hx := Window.mem_points.mp (inside (I := I) (d := d) (Window.mem_points.mpr ⟨hl,hu⟩))
    exact ⟨hx.1,hx.2,hm⟩
  have hh := (hc H (available_mask ha he)).2
  intro t ht
  exact (Nat.cast_le.mpr (WeightedLevel.active_le_D ht)).trans
    (hh.trans (rpow_le_rpow_of_exponent_le ((by norm_num : (1:ℝ) ≤ 2).trans hs.large) hv))

theorem meets (hp : MaskParameters A c ν) (hv : ν ≤ 1/10^10)
    (hs : MaskScale A.θ c (d:ℝ)) (ha : a ∈ T)
    (hl : I.n ≤ d^41) (hf : ¬ Failure A I a d c w)
    (hg : ¬ exceptional P T I.l A.b ((by norm_num : (1:ℝ) ≤ 2).trans hs.large) w) :
    SumsetModerate.Simultaneous P T A.b w I a d := by
  have hc := local_controls hs.large hp.c_pos hp.c_width hs.width hf
  have he := hc.maskWidth (T := {a}) (mem_singleton_self _)
    (rpow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨by exact_mod_cast hs.large,hl,ha,
    he.trans (rpow_le_rpow_of_exponent_le ((by norm_num : (1:ℝ) ≤ 2).trans hs.large)
      (hv.trans (by norm_num))),fun _ => hg⟩

theorem or_prob (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (D : Finset ℤ) (E F : Signs → Prop) :
    siteProb P D (fun w => E w ∨ F w) ≤ siteProb P D E + siteProb P D F := by
  unfold siteProb
  rw [← siteMean_add]
  apply siteMean_mono hP
  intro w
  by_cases he : E w <;> by_cases hf : F w <;> norm_num [he,hf]


structure ScaleOk (θ : Params) (c : ℝ) (d : ℕ) : Prop where
  localScale : MaskScale θ c (d:ℝ)
  concentration : 200000 ≤ (d:ℝ)^(0.017:ℝ)
  size : ∀ k s : ℕ, (d:ℝ)^(-0.001:ℝ) < progCost θ k s → (s:ℝ) ≤ (d:ℝ)^(2/10^10:ℝ)
  tail : exp (-((d:ℝ)^(0.04:ℝ))) ≤ (d:ℝ)^(-250:ℝ)

theorem scale_eventually (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) :
    ∀ᶠ d : ℕ in atTop, ScaleOk θ c d := by
  have h₁ := tendsto_natCast_atTop_atTop.eventually (eventually_maskScale θ hc hc')
  have h₂ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.017)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (200000:ℝ))
  filter_upwards [h₁,h₂,mask_card θ,exp_small] with d hd hl hk he
  exact ⟨hd,hl,hk,he⟩

theorem success_prob {k : ℕ} (hp : MaskParameters A c ν) (hs : ScaleOk A.θ c d)
    (hP : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p)
    (hn : 0 < I.n) (hl : I.n ≤ d^41) (hb : d^100 ≤ A.R)
    (hj : firstIndex d ∈ Λ)
    (hc : A.CleanOn Λ d (I.l+a) I.n P)
    (hw : (d:ℝ)^(-0.001:ℝ) < progCost A.θ k T.card) :
    siteProb P (domain I d T a) (fun w => Failure A I a d c w ∨
      exceptional P T I.l A.b ((by norm_num : (1:ℝ)≤2).trans hs.localScale.large) w)
      ≤ 2 * (d:ℝ)^(-250:ℝ) := by
  have hunit (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨A.θ.p_pos.le.trans (hP z).1, (hP z).2.trans (sub_le_self _ A.θ.p_pos.le)⟩
  have hd := hs.localScale.large
  have hd' := (show (1:ℝ) ≤ 2 by norm_num).trans hd
  have ht : (T.card:ℝ) ≤ (d:ℝ)^(0.0005:ℝ) :=
    (hs.size k _ hw).trans (rpow_le_rpow_of_exponent_le hd' (by norm_num))
  have hD : simultaneousSites (d:ℝ) T I.l ⊆ domain I d T a :=
    subset_union_right.trans subset_union_left
  rw [two_mul]
  exact (or_prob hunit _ _ _).trans (add_le_add
    (central_test hp hs.localScale hP (by exact_mod_cast hd) hn hl hb hj hc T)
    ((concentration_at hd' hd hs.concentration ht hD hunit A.b).trans hs.tail))

end Success
end MaskInduction
end

/-!
# Averaging the moderate estimates

On failure use the second moment of the original width and the
probability of the union of the local and simultaneous failures.
There is no independence hypothesis on these events or on the
choice of the candidate. On success take an optimizer separately
for each sign assignment.
-/

set_option autoImplicit false
open Finset PilotTransfer CarrierCount Real Filter
open scoped Classical
noncomputable section

namespace MaskInduction

variable {A : DefectSystem} {Λ : Finset ℕ} {P : Profile} {T : Finset ℤ}
    {K d₀ d k : ℕ} {a : ℤ} {c ν v C : ℝ} {I : Window} {w : Signs} {b : Bool}
    {H : Candidate} {D : Finset ℤ} {E : Signs → Prop}

namespace Success

theorem charge_failure (hd : 1 ≤ d) (hv : ν ≤ 1) (hw : (d:ℝ)^(-0.001:ℝ) ≤ v)
    (hs : √(widthSecond P T I.l I.n b) ≤ 6 * (d:ℝ)^ν)
    (he : siteProb P D E ≤ 2 * (d:ℝ)^(-250:ℝ)) :
    √(widthSecond P T I.l I.n b) * √(siteProb P D E) ≤ 12 * v := by
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpos := zero_lt_one.trans_le hp
  have hx : √(siteProb P D E) ≤ 2 * (d:ℝ)^(-125:ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,he.trans ?_⟩
    rw [mul_pow,sq ((d:ℝ)^(-125:ℝ)),← Real.rpow_add hpos,
      show (-125:ℝ)+(-125) = -250 by norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc
    _ ≤ 6*(d:ℝ)^ν * (2*(d:ℝ)^(-125:ℝ)) :=
      mul_le_mul hs hx (sqrt_nonneg _) (by positivity)
    _ = 12 * ((d:ℝ)^ν * (d:ℝ)^(-125:ℝ)) := by ring
    _ ≤ 12 * v := by
      rw [← Real.rpow_add hpos]
      exact mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_le hp (by linarith only [hv])).trans hw) (by norm_num)


theorem average (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (hD : maskSites T I.l I.n ⊆ D)
    (hc : 0 ≤ C) (hv : 0 ≤ v)
    (he : √(widthSecond P T I.l I.n b) * √(siteProb P D E) ≤ 12 * v)
    (hs : ∀ w, ¬ E w → ∀ H : Candidate, H.Admissible I.l I.n (masked T b w) →
      (H.size:ℝ) ≤ C * v * I.n) : I.mean P T b ≤ (C + 12) * v * I.n := by
  let f := fun w => (maskMax T I.l I.n b w:ℝ)
  have h₁ (w : Signs) : f w ≤ C * v * I.n + f w * (if E w then 1 else 0) := by
    by_cases h : E w
    · rw [if_pos h,mul_one]
      exact le_add_of_nonneg_left (by positivity)
    rw [if_neg h,mul_zero,add_zero]
    rcases Nat.eq_zero_or_pos (maskMax T I.l I.n b w) with hz|hz
    · rw [show f w = 0 by simp [f,hz]]
      positivity
    obtain ⟨H,hH,hh⟩ := idealMax_attained
      (l := I.l) (N := I.n) (A := masked T b w) hz
    have h₂ : f w = H.size := congrArg Nat.cast hh.symm
    exact h₂.trans_le (hs w h H hH)
  unfold Window.mean
  rw [← maskMean_enlarge P b hD]
  refine (siteMean_mono hP D h₁).trans ?_
  rw [siteMean_add, siteMean_const]
  exact (add_le_add le_rfl ((maskMax_on_event hP hD b E).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))).trans (le_of_eq (by ring))

end Success

open Success

theorem OnSuccess.average (h : OnSuccess A Λ P K d₀ C) (hC : 0 ≤ C)
    (hp : MaskParameters A c ν) (hv : ν ≤ 1/10^10) (hs : ScaleOk A.θ c d)
    (hscale : ∀ j ≥ firstIndex d, MaskScale A.θ c (dyadic j))
    (hP : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p)
    (hΛ : firstIndex d ∈ Λ) (hJ : ∀ j, firstIndex d ≤ j → j < A.index I.n → j ∈ Λ)
    (hr : Run T k a d) (hK : K ≤ k) (hk : 0 < k) (hd : d₀ < d)
    (hn : d < I.n) (hl : I.n ≤ d^41) (hb : I.n ≤ 2*A.R+1)
    (hspan : apSpan d k ≤ 2*A.R+1) (hbox : d^100 ≤ A.R)
    (hw : (d:ℝ)^(-0.001:ℝ) < progCost A.θ k T.card)
    (hc : A.CleanOn Λ d (I.l+a) I.n P) :
    I.mean P T A.b ≤ (C+12) * progCost A.θ k T.card * I.n := by
  have hunit (z : ℤ) : 0 ≤ P z ∧ P z ≤ 1 :=
    ⟨A.θ.p_pos.le.trans (hP z).1, (hP z).2.trans (sub_le_self _ A.θ.p_pos.le)⟩
  have hx : I.l ∈ sites I.l I.n := mem_sites.mpr ⟨le_rfl,by omega⟩
  have hxa : I.l+a ∈ sites (I.l+a) I.n := mem_sites.mpr ⟨le_rfl,by omega⟩
  have hwidth := width_clean hp hscale hP (hr.first hk) hx hr.1 hl hb hJ (hc _ hxa)
  have herr := success_prob hp hs hP (hr.1.trans hn) hl hbox hΛ hc hw
  have hcharge := charge_failure hr.1 hp.width_le hw.le hwidth herr
  apply Success.average hunit (mask_subset I d T a) hC
    ((rpow_nonneg (Nat.cast_nonneg _) _).trans hw.le) hcharge
  intro w hno H hH
  obtain ⟨hf,hg⟩ := not_or.mp hno
  exact h T a d k I hr hK hd hn hl hb hspan hbox hw hc w
    (meets hp hv hs.localScale (hr.first hk) hl hf hg) H hH
    (active_all hp hv hs.localScale (hr.first hk) hf hH)

end MaskInduction
end

/-!
# Finite moderate progression estimate conditional on success

Use the isolated or separated shifts for intervals of length at most
the step. Above that length the pointwise simultaneous estimate is
the remaining input. Both the general and the clean inequalities are
then obtained with the same finite pilot tests.
-/

set_option autoImplicit false
open Finset PilotTransfer CarrierCount Real Filter
open scoped Classical
noncomputable section

namespace MaskInduction

variable {A : DefectSystem} {Λ : Finset ℕ} {P : Profile} {T : Finset ℤ}
    {K d₀ d k N Q j₀ : ℕ} {a : ℤ} {c ν u C : ℝ} {I : Window} {g : ℤ → ℝ}
    {θ : Params}

structure Prepared (θ : Params) (c : ℝ) (j₀ d₀ : ℕ) : Prop where
  ready : Ready θ c j₀ d₀
  success : ∀ d, d₀ < d → Success.ScaleOk θ c d

theorem eventually_prepared (θ : Params) (hc : 0 < c) (hc' : c ≤ 1/2) (j₀ : ℕ) :
    ∀ᶠ d₀ : ℕ in atTop, Prepared θ c j₀ d₀ := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Success.scale_eventually θ hc hc')
  filter_upwards [eventually_ready θ hc hc' j₀,eventually_ge_atTop m] with d₀ h₀ hd
  exact ⟨h₀,fun d h => hm d (hd.trans h.le)⟩


theorem firstIndex_clog (d : ℕ) : firstIndex d = Nat.clog 2 d := by
  simpa only [firstIndex,Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 d

theorem Ready.mem (h : Ready A.θ c j₀ d₀) (hd : d₀ < d) (hb : d^100 ≤ A.R) :
    firstIndex d ∈ A.band j₀ (2*A.R+1) := by
  have h₁ : firstIndex d ≤ d := by
    rw [firstIndex_clog,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact Nat.lt_two_pow_self.le
  have h₂ : d ≤ A.R := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans hb
  exact mem_Icc.mpr ⟨(h d hd).1,
    (show firstIndex d ≤ 2*A.R+1 by omega).trans (A.le_index _)⟩

theorem large_span (h : Success.ScaleOk A.θ c d)
    (hr : Run T k a d) (hb : d^100 ≤ A.R)
    (hw : (d:ℝ)^(-0.001:ℝ) < progCost A.θ k T.card) : k*d ≤ 2*A.R+1 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hr.1
  have ht : T.card ≤ d := by
    have hh := (h.size _ _ hw).trans ((Real.rpow_le_rpow_of_exponent_le hd
      (show (2/10^10:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast hh
  have h₁ : k*d ≤ d^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (hr.card.trans ht)
  have h₂ := h₁.trans ((Nat.pow_le_pow_right hr.1 (by decide : 2 ≤ 100)).trans hb)
  omega

theorem loss_length (d : ℕ) {n : ℕ} (hn : 0 < n) :
    (d:ℝ) ≤ stepLoss d n * n :=
  (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp (le_max_right _ _)


theorem OnSuccess.cleanLarge (h : OnSuccess A (A.band j₀ (2*A.R+1)) P K d₀ C)
    (hC : 0 ≤ C) (hK : 0 < K) (hp : MaskParameters A c ν) (hv : ν ≤ 1/10^10)
    (hs : Prepared A.θ c j₀ d₀)
    (hP : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p)
    (hQ : 2*Q ≤ K) (hN : N ≤ K) (hi : SumsetModerate.IsolatedEstimate A.θ Q u)
    (he : SumsetModerate.SeparatedEstimate A.θ N u) (hu : 0 ≤ u) :
    CleanLarge A (A.band j₀ (2*A.R+1)) P K d₀ (max (C+12) (2*u*A.θ.c1)) := by
  intro T a d k I hr hk hd hn hl hb hsp hbox hw hc
  let B := max (C+12) (2*u*A.θ.c1)
  have h₁ : C+12 ≤ B := le_max_left _ _
  have h₂ : 2*u*A.θ.c1 ≤ B := le_max_right _ _
  have h₃ : 0 ≤ B := (show 0 ≤ C+12 by linarith).trans h₁
  have h₄ : 0 ≤ progCost A.θ k T.card := by unfold progCost; positivity
  have h₅ := mul_nonneg h₃ h₄
  have hk' := hK.trans_le hk
  have hscale := hs.success d hd
  have hd' : 2 ≤ d := by exact_mod_cast hscale.localScale.large
  have hΛ := hs.ready.mem hd hbox
  rcases le_or_gt I.n d with hlen | hlen
  · have hnear : SumsetModerate.Near I I d := by
      intro x hx
      obtain ⟨hlo,hhi⟩ := Window.mem_points.mp hx
      omega
    have hA : 1 ≤ A.A := by
      linarith only [hp.cost, hp.cost_pos, mul_le_mul_of_nonneg_left hp.c_small hp.cost_pos.le]
    rw [firstIndex_clog] at hΛ
    have hshort := SumsetModerate.short_window hi he hu hP hA hr
      (hQ.trans hk) (hN.trans hk) hk' hd' hlen hnear hn hl hΛ (large_span hscale hr hbox hw) hc
    rw [mul_assoc (max _ _ * _) (stepLoss d I.n)]
    exact hshort.trans (mul_le_mul (mul_le_mul_of_nonneg_right h₂ h₄)
      (loss_length _ hn) (Nat.cast_nonneg _) h₅)

  have hJ := CarrierCount.band_contains (S := A) (hs.ready d hd).1 hb
  have hmean := h.average hC hp hv hscale (hs.ready d hd).2 hP hΛ hJ
    hr hk hk' hd hlen hl hb hsp hbox hw hc
  refine hmean.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_right h₁ h₄).trans
    (le_mul_of_one_le_right h₅ (le_max_left _ _))

theorem OnSuccess.moderate (h : OnSuccess A (A.band j₀ (2*A.R+1)) P K d₀ C)
    (hC : 0 ≤ C) (hK : 0 < K) (hp : MaskParameters A c ν) (hv : ν ≤ 1/10^10)
    (hs : Prepared A.θ c j₀ d₀)
    (hP : ∀ z, A.θ.p ≤ P z ∧ P z ≤ 1-A.θ.p)
    (hQ : 2*Q ≤ K) (hN : N ≤ K) (hi : SumsetModerate.IsolatedEstimate A.θ Q u)
    (he : SumsetModerate.SeparatedEstimate A.θ N u) (hu : 0 ≤ u)
    (hg : ∀ z, A.weight (A.band j₀ (2*A.R+1)) (translate z P) ≤ g z) :
    Moderate A (A.band j₀ (2*A.R+1)) P K d₀
      (shortCost d₀ (A.coefficient j₀) (max (C+12) (2*u*A.θ.c1))) g :=
  (h.cleanLarge hC hK hp hv hs hP hQ hN hi he hu).moderate
    ((show 0 ≤ C+12 by linarith).trans (le_max_left _ _)) hK hp
    (hv.trans (by norm_num)) hs.ready hP hg

end MaskInduction
end

#print axioms MaskInduction.CleanLarge.moderate
#print axioms MaskInduction.Success.central_test
#print axioms MaskInduction.Success.active_all
#print axioms MaskInduction.Success.success_prob
#print axioms MaskInduction.OnSuccess.average
#print axioms MaskInduction.eventually_prepared
#print axioms MaskInduction.OnSuccess.cleanLarge
#print axioms MaskInduction.OnSuccess.moderate
