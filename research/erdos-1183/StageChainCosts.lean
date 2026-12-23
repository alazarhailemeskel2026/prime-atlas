import StageChainIncidence
import StageChainTilt

/-!
# Local and terminal costs in the growth induction

Fix a threshold K and a base a ≥ 1. An old support R is charged a^|R| and
each local enlargement multiplies that charge by at most a^|S|, with at
most three repeated factors deleted. An external row costs at most 2^K
for its overlaps while the support is smaller than K. The common factor
covers the final support up to size K+B for a local row-size bound B.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns

variable {V I β : Type} [LinearOrder V] [Fintype V]
  {g : Decision V} {A E : Finset (Config V)} {q : V → β} {τ a : ℝ}
  {K B : ℕ} {r : Row V ℝ} {b : Plan V} {R : Finset V} {f : V → ℝ}

def bill (a : ℝ) (r : Row V ℝ) (b : Plan V) : ℝ :=
  rowCharge r b / 2 * (8 * a ^ (rowSupport r).card)

def lastBill (a : ℝ) (K : ℕ) (q : V → β) (τ : ℝ) (r : Row V ℝ) (b : Plan V) : ℝ :=
  rowCharge r b / 2 * ((2 * a)^K * penalty q τ (rowSupport r))

def base (A : Finset (Config V)) (τ : ℝ) (K B : ℕ) : ℝ :=
  Real.exp (2 * τ * ((K+B : ℕ):ℝ)) * A.card

omit [LinearOrder V] [Fintype V] in
theorem base_nonneg (A : Finset (Config V)) (τ : ℝ) (K B : ℕ) :
    0 ≤ base A τ K B := mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)

omit [LinearOrder V] in
theorem bill_nonneg (ha : 1 ≤ a) (r : Row V ℝ) (b : Plan V) :
    0 ≤ bill a r b :=
  mul_nonneg (div_nonneg (charge_nonneg r b) (by norm_num))
    (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans ha) _))

omit [LinearOrder V] in
theorem lastBill_nonneg (ha : 1 ≤ a) (K : ℕ) (q : V → β) (τ : ℝ) (r : Row V ℝ)
    (b : Plan V) : 0 ≤ lastBill a K q τ r b :=
  mul_nonneg (div_nonneg (charge_nonneg r b) (by norm_num))
    (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans ha)) _)
      (penalty_pos _ _ _).le)

omit [Fintype V] in
/-- At threshold, or with up to one additional local row of overshoot,
there is no need for the event E to impose any restrictions. -/
theorem Moments.stop (H : Moments A g q τ) (hE : E ⊆ A) (ha : 1 ≤ a)
    (hk : K ≤ R.card) (hB : R.card ≤ K + B) (hf : Bounded f) :
    (∑ x ∈ E, gain g f R x * a^K) ≤ a^R.card * base A τ K B := by
  rw [← sum_mul, mul_comm]
  refine mul_le_mul (pow_le_pow_right₀ ha hk) ?_
    (sum_nonneg (fun x _ => hf.positive g R x)) (pow_nonneg (zero_le_one.trans ha) _)
  exact (H.raw hE hf R).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB)
      (mul_nonneg (by norm_num) H.nonneg))) (Nat.cast_nonneg _))

theorem local_step (ha : 1 ≤ a) (hb : b.sites.Nodup)
    (hthree : (rowSupport r ∩ R).card ≤ 3) (hf : Bounded f)
    {C : ℝ} (hc : 0 ≤ C)
    (hnext : ∀ f', Bounded f' →
       (∑ x ∈ E, gain g f' (R ∪ rowSupport r) x * a^K) ≤ a^(R ∪ rowSupport r).card * C) :
    (∑ x ∈ part E (Active r b g), gain g f R x * a^K) ≤
       bill a r b * (a^R.card * C) := by
  have ha0 := zero_le_one.trans ha
  rw [bill,mul_assoc]
  apply sum_active r b g hb E (fun x => gain g f R x * a^K)
    (fun x _ => mul_nonneg (hf.positive g R x) (pow_nonneg ha0 _)) (by positivity)
  intro j hj
  obtain ⟨f',hf',he⟩ := combine_sites hf hj hthree
  let S := rowSupport r
  calc
    _ ≤ ∑ x ∈ E, (2:ℝ)^3 * (gain g f' (R ∪ S) x * a^K) := by
      refine sum_le_sum ?_
      intro x _
      rw [mul_right_comm, ← mul_assoc ((2:ℝ)^3)]
      exact mul_le_mul_of_nonneg_right (he g x) (pow_nonneg ha0 _)
    _ ≤ (2:ℝ)^3 * (a^(R ∪ S).card * C) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hnext f' hf') (by norm_num)
    _ ≤ (2:ℝ)^3 * (a^(R.card + S.card) * C) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (card_union_le R S)) hc)
        (by norm_num)
    _ = _ := by rw [pow_add]; unfold S; ring

theorem Moments.external_step (H : Moments A g q τ) (hE : E ⊆ A) (ha : 1 ≤ a)
    (hb : b.sites.Nodup) (r : Row V ℝ) (hk : R.card ≤ K) (hf : Bounded f) (B : ℕ) :
    (∑ x ∈ part E (Active r b g), gain g f R x * a^K) ≤
      lastBill a K q τ r b * (a^R.card * base A τ K B) := by
  have ha0 := zero_le_one.trans ha
  have hc := base_nonneg A τ K B
  have hp := (penalty_pos q τ (rowSupport r)).le
  have ht := mul_nonneg (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha0) K) hp
  have hr : Real.exp (2 * τ * R.card) * A.card ≤ base A τ K B :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk.trans (Nat.le_add_right K B)))
        (mul_nonneg (by norm_num) H.nonneg))) (Nat.cast_nonneg _)
  have hd : base A τ K B ≤ a^R.card * base A τ K B :=
    le_mul_of_one_le_left hc (one_le_pow₀ ha)
  rw [lastBill,mul_assoc]
  apply sum_active r b g hb E (fun x => gain g f R x * a^K)
    (fun x _ => mul_nonneg (hf.positive g R x) (pow_nonneg ha0 _))
    (mul_nonneg ht (mul_nonneg (pow_nonneg ha0 _) hc))
  intro j hj
  calc
    _ = (∑ x ∈ E, gain g f R x * gain g j (rowSupport r) x) * a^K := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    _ ≤ (2^R.card * (Real.exp (2 * τ * R.card) * penalty q τ (rowSupport r) * A.card)) *
        a^K := mul_le_mul_of_nonneg_right (H.terminal hE hf hj R _) (pow_nonneg ha0 _)
    _ = 2^R.card * a^K * penalty q τ (rowSupport r) *
        (Real.exp (2 * τ * R.card) * A.card) := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
          (pow_nonneg ha0 _)) hp)
        (hr.trans hd) (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ha0 _)) hp)

#print axioms local_step
#print axioms Moments.external_step

end StageChain
