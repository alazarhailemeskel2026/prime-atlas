import SparsePenaltyMask
import LevelProductSupport
import PilotTransferDifferences
import Mathlib.Tactic.Ring

/-!
# Mean and upper tail of a masked optimum

Use the finite independent Bernoulli law of PilotTransfer. Both the
penalized and unpenalized maximum depend on at most n s coordinates,
where n is the carrier size and s is the mask size. The mean estimate
allows unequal probabilities and the tail estimate uses the cubic
width sensitivity. A larger ambient experiment can contain unused
coordinates without weakening the exponent.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty.Test
open Finset WeightedPoset PilotTransfer LevelProduct
open scoped Classical

variable (G : Test) {p : Profile} {E : Finset ℤ}

def inputs : Finset ℤ := sums G.sites G.mask

def signal (w : Signs) : ℝ := G.optimum {z | w z = true}

def mean (p : Profile) : ℝ := siteMean p G.inputs G.signal

theorem inputs_bound : G.inputs.card ≤ G.sites.card * G.mask.card :=
  card_image_le.trans (card_product _ _).le

theorem reads {x t : ℤ} (hx : x ∈ G.sites) (ht : t ∈ G.mask) : x+t ∈ G.inputs :=
  mem_sums.mpr ⟨x, hx, t, ht, rfl⟩

theorem signal_mono {w v : Signs} (h : ∀ z ∈ G.inputs, w z = true → v z = true) :
    G.signal w ≤ G.signal v := by
  unfold signal
  have hw := G.attained {z | w z = true}
  generalize G.optimum {z | w z = true} = m at hw ⊢
  cases hw with
  | empty => exact G.optimum_nonneg _
  | @model B ord fin b u hv =>
    have hv' : G.Valid {z | v z = true} b u := by
      refine ⟨hv.positive, hv.bound, hv.allowed, ?_⟩
      exact fun I hi t ht => h _ (G.reads (hv.allowed I hi) ht) (hv.tests I hi t ht)
    exact G.le_optimum (.model hv')

theorem depends : DependsOn G.inputs G.signal := by
  intro w v he
  exact le_antisymm (G.signal_mono (fun z hz => (he z hz).symm.trans))
    (G.signal_mono (fun z hz => (he z hz).trans))

theorem mean_enlarge (p : Profile) (he : G.inputs ⊆ E) :
    siteMean p E G.signal = G.mean p := G.depends.enlarge p he

theorem start_product (p : Profile) {x : ℤ} (hx : x ∈ G.sites) :
    siteMean p G.inputs (fun w => if masked G.mask true w x then 1 else 0) =
      ∏ t ∈ G.mask, p (x + t) := by
  let D := G.mask.image (fun t => x + t)
  have hd : D ⊆ G.inputs := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    exact G.reads hx ht
  have he (w : Signs) : masked G.mask true w x ↔ ∀ z ∈ D, w z = true := by
    simp only [D, masked, forall_mem_image]
  simp_rw [he]
  rw [siteMean_cylinder p hd]
  exact prod_image (fun _ _ _ _ h => add_left_cancel h)

theorem signal_bound (w : Signs) : G.signal w ≤ G.cap *
    ∑ x ∈ G.sites, if masked G.mask true w x then 1 else 0 := by
  have h := G.optimum_le_starts {z | w z = true}
  rw [mul_comm] at h
  have e : ((G.starts {z | w z = true}).card : ℝ) =
      ∑ x ∈ G.sites, if masked G.mask true w x then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have he : G.starts {z | w z = true} = G.sites.filter (masked G.mask true w) := by
      ext z
      simp only [starts, mem_filter, masked, Set.mem_setOf_eq]
    rw [he]
  rwa [e] at h

/-- The expectation bound before bounding individual retention probabilities. -/
theorem mean_product (hp : ∀ z, 0 ≤ p z ∧ p z ≤ 1) :
    G.mean p ≤ G.cap * ∑ x ∈ G.sites, ∏ t ∈ G.mask, p (x+t) := by
  have h := siteMean_mono hp G.inputs G.signal_bound
  rw [siteMean_const_mul, siteMean_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun x hx => (G.start_product p hx).le)) G.cap_nonneg)

theorem mean_bound (hp : ∀ z, 0 ≤ p z ∧ p z ≤ 1) {q : ℝ}
    (hq : ∀ z ∈ G.inputs, p z ≤ q) :
    G.mean p ≤ G.cap * ((G.sites.card : ℝ) * q ^ G.mask.card) := by
  refine (G.mean_product hp).trans (mul_le_mul_of_nonneg_left ?_ G.cap_nonneg)
  calc
    _ ≤ ∑ _x ∈ G.sites, ∏ _t ∈ G.mask, q :=
      sum_le_sum fun _ hx => prod_le_prod (fun _ _ => (hp _).1)
        (fun _ ht => hq _ (G.reads hx ht))
    _ = _ := by rw [prod_const, sum_const, nsmul_eq_mul]

theorem changes : SiteBounds G.inputs (fun _ => G.oscillation) G.signal := by
  intro z _ w v he
  refine G.one_site (d := z) ?_
  intro x hx
  change w x = true ↔ v x = true
  rw [he x hx]

def varianceBudget : ℝ :=
  (G.sites.card : ℝ) * G.mask.card * G.oscillation ^ 2

theorem changes_sq : (∑ _x ∈ G.inputs, G.oscillation ^ 2) ≤ G.varianceBudget := by
  rw [sum_const, nsmul_eq_mul, varianceBudget, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr G.inputs_bound) (sq_nonneg _)

/-- Ambient inputs outside the shifted carrier have no effect. -/
theorem tail (hp : ∀ z, 0 ≤ p z ∧ p z ≤ 1) (he : G.inputs ⊆ E) {M V t : ℝ}
    (hm : G.mean p ≤ M) (hv : G.varianceBudget ≤ V) (hv' : 0 < V) (ht : 0 < t) :
    siteProb p E (fun w => M + t < G.signal w) ≤ Real.exp (-(t ^ 2) / (2 * V)) := by
  have hd : DependsOn G.inputs (fun w => if M + t < G.signal w then 1 else 0) := by
    intro w v h
    simp only [G.depends w v h]
  rw [siteProb, hd.enlarge p he]
  exact G.changes.tail hp hm (G.changes_sq.trans hv) hv' ht

theorem variance_bound {C : ℝ} (hc : 1 ≤ C) (hm : G.multiplier ≤ C) (hθ : 1 ≤ G.price) :
    G.varianceBudget ≤
      16 * C^2 * G.sites.card * (G.mask.card : ℝ)^3 * G.cap^6 * G.price^2 := by
  have h₁ : 1 ≤ C * G.price := one_le_mul_of_one_le_of_one_le hc hθ
  have h₂ := mul_le_mul_of_nonneg_right hm G.price_nonneg
  have h₃ : G.oscillation ≤ G.lostBudget * (2 * (C * G.price)) := by
    rw [oscillation, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) G.lostBudget_nonneg
  have h₄ := pow_le_pow_left₀ G.oscillation_nonneg h₃ 2
  unfold varianceBudget
  refine (mul_le_mul_of_nonneg_left h₄ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans ?_
  unfold lostBudget
  exact le_of_eq (by ring)

#print axioms mean_product
#print axioms mean_bound
#print axioms tail
#print axioms variance_bound
end SparsePenalty.Test
