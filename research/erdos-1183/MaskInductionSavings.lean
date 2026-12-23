import MaskInductionBase
import MaskInductionNumbers

/-!
# Short- and long-progression factors

The persistent factor is a finite weighted poset. Its support is the
actual set of unshifted ideal weights. We use the progression stability
inequality as a separate structural input. All growth and decay estimates
below are then numerical or finite set arguments.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction

/-- A common upper bound C may be enlarged before the induction begins. -/
structure Scale where
  K : ℕ
  positive : 0 < K
  cutoff : ℕ
  C : ℝ
  one : 1 ≤ C

def Scale.threshold (c : Scale) : ℕ := 2^(c.K + 2)
def Scale.critical (c : Scale) := 100 * c.threshold
theorem Scale.pos (c : Scale) : 0 < c.C := zero_lt_one.trans_le c.one

theorem Scale.le_threshold (c : Scale) : c.K ≤ c.threshold :=
  (show c.K < 2^c.K from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right c.K 2))

/-- Integer support of H before the rank shift. -/
def supp (H : Candidate) : Finset ℤ :=
  (WeightedPoset.support H.weight).image (fun n : ℕ => (n : ℤ))

def height (H : Candidate) := Real.logb 2 (H.size : ℝ)

def deficit (H : Candidate) : ℝ := (supp H).card - height H

theorem supp_card (H : Candidate) : (supp H).card = (WeightedPoset.support H.weight).card :=
  card_image_of_injective _ (fun _ _ h => Int.ofNat_inj.mp h)

theorem supp_zero (H : Candidate) : 0 ∈ supp H :=
  mem_image.mpr ⟨0, (WeightedPoset.support_endpoints H.weight).1, rfl⟩

theorem supp_pos (H : Candidate) (hn : Nonempty H.carrier) :
    ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∈ supp H := by
  have hc : 0 < Fintype.card H.carrier := Fintype.card_pos_iff.mpr hn
  have hm := WeightedPoset.card_le_mass H.weight H.positive univ
  rw [card_univ] at hm
  exact ⟨_, hc.trans_le hm, mem_image_of_mem _ (WeightedPoset.support_endpoints H.weight).2.1⟩

theorem height_power (H : Candidate) : (2 : ℝ) ^ height H = H.size := by
  have h : 0 < H.size := card_pos.mpr ⟨_, WeightedPoset.empty_ideal⟩
  exact Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr h)

theorem deficit_ge_one (H : Candidate) : 1 ≤ deficit H := by
  obtain ⟨hl, _, hu⟩ := WeightedPoset.support_bounds H.weight H.positive
  have hh : height H ≤ Fintype.card H.carrier := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
    rw [height_power, Real.rpow_natCast]
    unfold Candidate.size
    exact_mod_cast hu
  rw [deficit, supp_card]
  have he : (Fintype.card H.carrier : ℝ) + 1 ≤ (WeightedPoset.support H.weight).card := by
    exact_mod_cast hl
  linarith

/-- A choice of longest arithmetic progression in the actual support. -/
structure Factor where
  H : Candidate
  nonempty : Nonempty H.carrier
  l : ℕ
  anchor : ℤ
  d : ℕ
  positive : 0 < l
  run : Run (supp H) l anchor d
  longest : ∀ k, HasRun (supp H) k → k ≤ l

variable {θ : Params} {c : Scale}

/-- Stability with coefficient σ/100. A stronger bound at any smaller
    positive coefficient implies this estimate as well. -/
def Stability (θ : Params) (c : Scale) : Prop :=
  ∀ F : Factor, height F.H ≤ F.l +
    sigma θ / 100 * ((supp F.H).card - (F.l : ℝ)) + c.C

def progCost (θ : Params) (k Z : ℕ) : ℝ :=
  (2 : ℝ)^(-(k : ℝ) - rho θ * ((Z : ℝ) - k))

theorem prog_simple (θ : Params) (k s : ℕ) : progCost θ k s ≤ decay (sigma θ) s := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have h₁ : rho θ ≤ 1 := by unfold rho; linarith [xi_le_one θ]
  have h₂ : sigma θ ≤ rho θ := by unfold sigma; linarith [rho_pos θ]
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

def recConst (θ : Params) (c : Scale) : ℝ :=
  (2 : ℝ)^((c.threshold : ℝ) + c.C + sigma θ)

def strongConst (θ : Params) (c : Scale) : ℝ :=
  (2 : ℝ)^(c.C + rho θ)

def weightedConst (θ : Params) (c : Scale) : ℝ :=
  strongConst θ c * (2 : ℝ)^(weightedRate θ * ((c.critical : ℝ)+1))

theorem recConst_pos (θ : Params) (c : Scale) : 0 < recConst θ c :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem weightedConst_pos (θ : Params) (c : Scale) : 0 < weightedConst θ c :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)

namespace Factor
variable (F : Factor) {T : Finset ℤ}

def z : ℕ := (supp F.H).card

def group (c : Scale) : ℕ :=
  if F.z ≤ c.critical then c.critical else ⌈2000 * deficit F.H⌉₊

theorem grows (ht : 0 ∈ T) : T.card + 1 ≤ (maskSum T (supp F.H)).card := by
  have hb := sum_lower (show T.Nonempty from ⟨_, ht⟩)
    (show (supp F.H).Nonempty from ⟨_, supp_zero _⟩)
  have hn : 0 < Fintype.card F.H.carrier := Fintype.card_pos_iff.mpr F.nonempty
  have hc := (WeightedPoset.support_bounds F.H.weight F.H.positive).1
  rw [supp_card] at hb
  omega

private theorem log_growth (hn : ¬ HasRun T c.K) :
    stepRate θ c.K * T.card ≤ sigma θ / 4 *
      (((maskSum T (supp F.H)).card : ℝ) - T.card) := by
  obtain ⟨d, hd, hm⟩ := supp_pos F.H F.nonempty
  have hg := run_growth hn hd (supp_zero F.H) hm
  have hinc := card_le_card (left_subset_sum T (supp_zero F.H))
  have hcast : (T.card : ℝ) ≤
      (((maskSum T (supp F.H)).card : ℝ) - T.card) * c.K := by
    have h := (Nat.cast_le (α := ℝ)).mpr hg
    rw [Nat.cast_mul, Nat.cast_sub hinc] at h
    exact h
  have hk : 0 < (c.K : ℝ) := Nat.cast_pos.mpr c.positive
  rw [stepRate, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hcast (sigma_pos θ).le]

/-- Growth pays simultaneously for the added support and the original shifts. -/
theorem short_saving (hs : Stability θ c) (ht : 0 ∈ T) (hn : ¬ HasRun T c.K)
    (hl : F.l < c.threshold) :
    (F.H.size : ℝ) * decay (sigma θ) (maskSum T (supp F.H)).card ≤
      recConst θ c * decay (sigma θ) T.card * decay (recRate θ) F.z *
        decay (stepRate θ c.K) T.card := by
  rw [← height_power]
  unfold recConst decay recRate z
  simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hb := sum_lower (show T.Nonempty from ⟨_, ht⟩)
    (show (supp F.H).Nonempty from ⟨_, supp_zero _⟩)
  have hc : (T.card : ℝ) + (supp F.H).card ≤ (maskSum T (supp F.H)).card + (1 : ℝ) := by
    exact_mod_cast hb
  have hσ := sigma_pos θ
  have h₁ := mul_le_mul_of_nonneg_left hc hσ.le
  have h₂ : (F.l : ℝ) ≤ c.threshold := by exact_mod_cast hl.le
  have h₃ := F.log_growth (θ := θ) hn
  have h₄ := mul_nonneg hσ.le (Nat.cast_nonneg F.l)
  have h₅ := mul_nonneg hσ.le (Nat.cast_nonneg (supp F.H).card)
  linarith only [h₁, h₂, h₃, h₄, h₅, hs F, hσ]

/-- The weighted long-progression estimate gains an exponential factor
    in the support deficit. This form is also used for padded estimates. -/
theorem long_saving (hs : Stability θ c) (ht : 0 ∈ T) :
    (F.H.size : ℝ) * progCost θ F.l (maskSum T (supp F.H)).card ≤
      strongConst θ c * decay (sigma θ) T.card *
        (2 : ℝ)^(-(rho θ / 2) * deficit F.H) := by
  rw [← height_power]
  unfold progCost decay strongConst deficit
  simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hb := sum_lower (show T.Nonempty from ⟨_, ht⟩)
    (show (supp F.H).Nonempty from ⟨_, supp_zero _⟩)
  have hc : (T.card : ℝ) + (supp F.H).card ≤ (maskSum T (supp F.H)).card + (1 : ℝ) := by
    exact_mod_cast hb
  have hr := rho_pos θ
  have h₁ := mul_le_mul_of_nonneg_left hc hr.le
  have h₂ : (F.l : ℝ) ≤ (supp F.H).card := by exact_mod_cast F.run.card
  have h₃ : 0 ≤ 1 - rho θ / 2 := by unfold rho; linarith [xi_le_one θ]
  have h₄ := mul_le_mul_of_nonneg_left (hs F) h₃
  have h₅ := mul_nonneg hr.le (sub_nonneg.mpr h₂)
  have h₆ := mul_nonneg hr.le h₅
  have h₇ := mul_nonneg hr.le (Nat.cast_nonneg T.card)
  have h₈ := mul_nonneg hr.le c.pos.le
  unfold sigma at h₄ ⊢
  linarith only [h₁, h₄, h₅, h₆, h₇, h₈]

theorem group_le (c : Scale) :
    (F.group c : ℝ) ≤ c.critical + (1 : ℝ) + 2000 * deficit F.H := by
  have h := deficit_ge_one F.H
  unfold group
  split
  · linarith
  · have hh := Nat.ceil_lt_add_one (show 0 ≤ 2000 * deficit F.H by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) c.critical]

theorem weighted_saving (hs : Stability θ c) (ht : 0 ∈ T) :
    (F.H.size : ℝ) * progCost θ F.l (maskSum T (supp F.H)).card ≤
      weightedConst θ c * decay (sigma θ) T.card * decay (weightedRate θ) (F.group c) := by
  refine (F.long_saving hs ht).trans ?_
  unfold strongConst weightedConst decay
  simp only [strongConst, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  unfold weightedRate
  linarith only [mul_le_mul_of_nonneg_left (F.group_le c) (rho_pos θ).le]

end Factor
#print axioms deficit_ge_one
#print axioms Factor.grows
#print axioms Factor.short_saving
#print axioms Factor.long_saving
#print axioms Factor.weighted_saving
end MaskInduction
