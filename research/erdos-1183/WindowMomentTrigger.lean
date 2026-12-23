import WindowMomentPayments
import PredictableSigns

/-!
# Base-two gains and the late test

The monitored quantity is a sum of base-two logarithms over the
allowed positions and the stages before a cut. An individual bound
on the exponential of the compensated gain gives the early product
cap used in the window estimate.

On the trigger, count the eligible positions at the test stage and
the subset locked to the opposite sign. At least one tenth must have
this opposite sign, and the corresponding factors are at most 2ρ
with ρ ≤ 2^(-99). A product bound follows for the full allowed set,
including the ineligible unit factors. Substituting it into the two
fixed branches establishes the replacement inequality on that word.

The monitor estimates, the no-deferral condition implicit in the
count of opposite locked signs, and the marker supply are inputs
at the realized outcome. No law is conditioned on the trigger.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Monitor
open Branch

variable {P J : Type} {U : Finset P} {T : Finset J} {ρ v : ℝ}

/-- Gain on a fixed rectangle of stages and allowed positions. -/
def gain (f : P → J → ℝ) (T : Finset J) (U : Finset P) : ℝ :=
  ∑ j ∈ T, ∑ p ∈ U, Real.logb 2 (f p j)

theorem block_gain {f : P → J → ℝ} (hf : ∀ p ∈ U, ∀ j ∈ T, 0 < f p j) :
    block f T U = (2 : ℝ) ^ gain f T U := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  unfold block gain
  rw [Real.rpow_sum_of_pos h2]
  apply prod_congr rfl
  intro j hj
  rw [Real.rpow_sum_of_pos h2]
  exact prod_congr rfl fun p hp => (Real.rpow_logb h2 (by norm_num) (hf p hp j hj)).symm

/-- The individual monitor bounds the compensated exponential. -/
theorem gain_cap {g D γ : ℝ} (hy : (2 : ℝ) ^ (g - D) ≤ 2 ^ γ) : g ≤ γ + D := by
  by_contra h
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (show γ < g - D by linarith)).not_ge hy

/-- A sufficient marker supply for the exponents used by the late test. -/
theorem marker_supply {m : ℝ} {n : ℕ} (hm : 1 ≤ m)
    (hn : m ^ (0.998 : ℝ) ≤ 2 * n) :
    m ^ (0.992 : ℝ) ≤ 44 / 5 * n := by
  have hc := Real.rpow_le_rpow_of_exponent_le hm
    (by norm_num : (0.992 : ℝ) ≤ 0.998)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A is the eligible group. O consists of positions locked to the
opposite sign there. Only these counts and the small factors are needed. -/
def Balanced (f : P → ℝ) (U : Finset P) (ρ v : ℝ) : Prop :=
  ∃ A O : Finset P, A ⊆ U ∧ O ⊆ A ∧
    (∀ p ∈ U, p ∉ A → f p = 1) ∧
    (∀ p ∈ O, f p ≤ 2 * ρ) ∧
    A.card ≤ 10 * O.card ∧ v ≤ 44 / 5 * A.card

/-- Pull back the raw site counts to eligible positions. Distinctness
is required only on this eligible group. -/
theorem counts_of_sites {V : Type} [DecidableEq V] {A : Finset P}
    (idx : P → V) (x : PredictableSigns.Config V) (hi : Set.InjOn idx A)
    (htest : ∀ b : Bool, (A.image idx).card ≤
      10 * ((A.image idx).filter fun i => x i = b).card) :
    ∀ b : Bool, A.card ≤ 10 * (A.filter fun p => x (idx p) = b).card := by
  intro b
  have hc := htest b
  rw [card_image_of_injOn hi, filter_image] at hc
  exact hc.trans (Nat.mul_le_mul_left _ card_image_le)

/-- The raw two-sided counting test supplies the required opposite
subset when every eligible position is accepted by the decision rule.
The assertion is conditional on the realized signs, with no probability
model for this subset. -/
theorem balanced_of_raw {V : Type} {f : P → ℝ} {A : Finset P}
    (idx : P → V) (accept : PredictableSigns.Decision V)
    (x : PredictableSigns.Config V) (target : Bool)
    (ha : A ⊆ U) (hinactive : ∀ p ∈ U, p ∉ A → f p = 1)
    (hactive : ∀ p ∈ A, f p = 1 + (if target then (1 : ℝ) else -1) *
      (1 - 2 * ρ) * PredictableSigns.Z accept (idx p) x)
    (hno : ∀ p ∈ A, accept (idx p) x = true)
    (htest : ∀ b : Bool, A.card ≤ 10 * (A.filter fun p => x (idx p) = b).card)
    (hsupply : v ≤ 44 / 5 * A.card) :
    Balanced f U ρ v := by
  refine ⟨A, A.filter (fun p => x (idx p) = !target), ha,
    filter_subset _ _, hinactive, ?_, htest (!target), hsupply⟩
  intro p hp
  obtain ⟨hpa, he⟩ := mem_filter.mp hp
  rw [hactive p hpa]
  cases target <;>
    simp [PredictableSigns.Z, PredictableSigns.raw, hno p hpa, he]

/-- A matching sign contributes at most one bit and each opposite
sign loses at least 97 bits. The exponent is at most -8.8 times
the size of the eligible group. -/
theorem Balanced.test {f : P → ℝ} (h : Balanced f U ρ v)
    (hρ : ρ ≤ (2 : ℝ) ^ (-99 : ℝ))
    (hn : ∀ p ∈ U, 0 ≤ f p) (hu : ∀ p ∈ U, f p ≤ 2) :
    (∏ p ∈ U, f p) ≤ (2 : ℝ) ^ (-v) := by
  obtain ⟨A, O, ha, ho, hinactive, hbad, hcount, hsupply⟩ := h
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hsmall : 2 * ρ ≤ (2 : ℝ) ^ (-97 : ℝ) := by
    calc
      _ ≤ 2 * (2 : ℝ) ^ (-99 : ℝ) := mul_le_mul_of_nonneg_left hρ h2.le
      _ = (2 : ℝ) ^ (1 + (-99 : ℝ)) := by rw [Real.rpow_add h2, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h1 : (∏ p ∈ A \ O, f p) ≤ (2 : ℝ) ^ (A \ O).card := by
    have hs : A \ O ⊆ U := sdiff_subset.trans ha
    simpa only [prod_const] using prod_le_prod (s := A \ O)
      (fun p hp => hn p (hs hp)) (fun p hp => hu p (hs hp))
  have h2' : (∏ p ∈ O, f p) ≤ ((2 : ℝ) ^ (-97 : ℝ)) ^ O.card := by
    simpa only [prod_const] using prod_le_prod (s := O)
      (fun p hp => hn p (ha (ho hp))) (fun p hp => (hbad p hp).trans hsmall)
  rw [← prod_subset ha hinactive, ← prod_sdiff ho]
  refine (mul_le_mul h1 h2' (prod_nonneg fun p hp => hn p (ha (ho hp))) (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2]
  have hc : ((A \ O).card : ℝ) + O.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ho
  have hb : (A.card : ℝ) ≤ 10 * O.card := by exact_mod_cast hcount
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Monitor

namespace Plan
open Branch Monitor
variable {Ω J H K V Q : Type} {d k t : ℕ}
  {W : Plan Ω J Bool H K V Q d k t}
  {p : Draw t (Fin d)} {i : Fin t} {w : Ω}
  {ρ B D γ u v : ℝ} {T L : Finset J} {M R : Finset (Fin k)}

/-- The lower bound on the sentinel means gives the positivity
needed to take logarithms, even before any erasures. -/
theorem array_pos (hl : Locked (W.array p i w) T univ) (hp : 0 < ρ)
    (hmean : ∀ l, 2 * ρ ≤ W.mean T (p i) l w)
    (l : Fin k) (j : J) (hj : j ∈ T) : 0 < W.array p i w l j := by
  refine lt_of_le_of_ne (hl.nonneg l (mem_univ _) j hj) ?_
  intro he
  have hz : W.mean T (p i) l w = 0 := by
    unfold mean
    exact prod_eq_zero hj he.symm
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) hp).not_ge ((hmean l).trans_eq hz)

/-- A deterministic branch on a monitored prefix. Here γ can be the
previous monitor exponent plus its individual-row allowance. -/
theorem pay_monitored_single [DecidableEq J] (hl : Locked (W.array p i w) T univ)
    (hp : 0 < ρ) (hmean : ∀ l, 2 * ρ ≤ W.mean T (p i) l w)
    (hk : W.keep p i) (hL : L ⊆ T) (hR : R.card ≤ 2)
    (hy : (2 : ℝ) ^ (gain (W.array p i w) (T \ L) (univ \ M) - D) ≤ 2 ^ γ)
    (hu : W.Uses p i true T L ((univ \ M) \ R))
    (ha : W.restoreCost p i ρ * (2 ^ M.card * 2 ^ (γ + D) * 4) ≤ W.scalar p i true) :
    W.word T ρ p i w ≤ (W.terms p).value T i w := by
  refine pay_single hl hp hk hL hR (c := (2 : ℝ) ^ (γ + D)) (by positivity) ?_ hu ha
  rw [block_gain (T := T \ L) (U := univ \ M)
    (fun l _ j hj => array_pos hl hp hmean l j (mem_sdiff.mp hj).1)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (gain_cap hy)

/-- A monitored two-branch replacement. The evidence from the test
is used only when the threshold is crossed. The retained masks are
specified independently for both terms. -/
theorem pay_monitored_double [DecidableEq J] (hl : Locked (W.array p i w) T univ)
    (hp : 0 < ρ) (hρ : ρ ≤ (2 : ℝ) ^ (-99 : ℝ))
    (hmean : ∀ l, 2 * ρ ≤ W.mean T (p i) l w)
    (hk : W.keep p i) (hL : L ⊆ T) (hR : R.card ≤ 2) {j : J} (hj : j ∈ L)
    (hy : (2 : ℝ) ^ (gain (W.array p i w) (T \ L) (univ \ M) - D) ≤ 2 ^ γ)
    (hD : γ + D ≤ B + v / 2)
    (ht : B - u < gain (W.array p i w) (T \ L) (univ \ M) →
      Balanced (fun l => W.array p i w l j) (univ \ M) ρ v)
    (hu : W.Uses p i true T L ((univ \ M) \ R))
    (hu' : W.Uses p i false T (L.erase j) ((univ \ M) \ R))
    (ha : W.restoreCost p i ρ * (2 ^ M.card * 2 ^ (B - u) * 4) ≤ W.scalar p i true)
    (ha' : W.restoreCost p i ρ * (2 ^ M.card * 2 ^ (B - v / 2) * 4) ≤ W.scalar p i false) :
    W.word T ρ p i w ≤ (W.terms p).value T i w := by
  refine pay_double hl hp hk hL hR hj (g := gain (W.array p i w) (T \ L) (univ \ M))
    ?_ ((gain_cap hy).trans hD) ?_ hu hu' ha ha'
  · exact block_gain fun l _ r hr => array_pos hl hp hmean l r (mem_sdiff.mp hr).1
  · intro htr
    exact (ht htr).test hρ
      (fun l _ => hl.nonneg l (mem_univ _) j (hL hj))
      (fun l _ => hl.cap l (mem_univ _) j (hL hj))

#print axioms Monitor.block_gain
#print axioms Monitor.counts_of_sites
#print axioms Monitor.balanced_of_raw
#print axioms Monitor.Balanced.test
#print axioms pay_monitored_single
#print axioms pay_monitored_double

end Plan
end WindowMoment
