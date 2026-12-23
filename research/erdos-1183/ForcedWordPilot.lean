import ForcedWordBalance

/-!
# From deterministic balance to the pilot product

The transfer parameter θ.p is q in the forced-word construction.
The two-valued profile realizes the favored signs on [0,N). We prove
the product bound for either target, including the small steps. On
the remaining range the only inputs about the stage assignment concern
the selected halves. The last lemma handles the same lengths inside a
full window.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace ForcedWord

variable {L : Type} {c : Config} {N x d k m : ℕ} {s : Sign} {ξ : Effect}
  {slow : ℕ → L} {p q A ε : ℝ} {θ : Params}

def high (q : ℝ) (b : Bool) : ℝ := if b then 1 - q else q

def profile (q : ℝ) (s : Sign) : Profile := fun z => high q (s z.toNat)

theorem profile_values (q : ℝ) (s : Sign) (z : ℤ) :
    profile q s z = q ∨ profile q s z = 1-q := by
  unfold profile high
  split <;> simp

theorem site_prob (q : ℝ) (b u : Bool) :
    colorProb b (high q u) = if u = !b then q else 1-q := by
  cases b <;> cases u <;> simp [colorProb, high]

theorem profile_ap (q : ℝ) (s : Sign) (b : Bool) (x d k : ℕ) :
    ap b d k x (profile q s) =
      ∏ j ∈ range k, (if s (x+j*d) = !b then q else 1-q) := by
  unfold ap
  apply prod_congr rfl
  intro j _
  simp only [profile, ← Nat.cast_add, Int.toNat_natCast, site_prob]

/-- Sufficient numerical condition on the low pilot value. -/
structure Strong (p q A : ℝ) : Prop where
  q_pos : 0 < q
  q_half : q < 1/2
  A_pos : 0 < A
  strength : 10*A < p^2 / 4096 * Real.logb 2 (1/q)

theorem Strong.density (h : Strong p q A) :
    A * Real.log 2 ≤ p^2 / 2048 * (- Real.log q) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := h.strength
  rw [Real.logb, one_div, Real.log_inv, ← mul_div_assoc, lt_div_iff₀ h₂] at he
  linarith [mul_pos h.A_pos h₂]

theorem Strong.power (h : Strong p q A) {j k : ℕ}
    (hj : p^2 / 2048 * k ≤ j) : q^j ≤ (2:ℝ) ^ (-(A * k)) := by
  have hq : 0 ≤ - Real.log q := neg_nonneg.mpr
    (Real.log_nonpos h.q_pos.le (by linarith [h.q_half]))
  have hleft : q^j = Real.exp (j * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log h.q_pos]
  rw [hleft, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_monotone
  linarith [mul_le_mul_of_nonneg_right hj hq,
    mul_le_mul_of_nonneg_right h.density (Nat.cast_nonneg k)]

theorem count_card (s : Sign) (b : Bool) (x d k : ℕ) :
    count s b x d k = (((range k).filter fun j => s (x+j*d) = b).card:ℝ) := by
  calc
    _ = ∑ _j ∈ (range k).filter (fun j => s (x+j*d) = b), (1:ℝ) := by
      simp only [sum_filter, count, total]
      apply sum_congr rfl
      intro j _
      by_cases h : s (x+j*d) = b <;> simp [mark, h]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

theorem Balanced.ap_le (hs : Balanced s (p^2/2048) x d k) (h : Strong p q A) (b : Bool) :
    ap b d k x (profile q s) ≤ (2:ℝ) ^ (-(A * k)) := by
  have hc := hs (!b)
  rw [count_card] at hc
  rw [profile_ap]
  refine le_trans ?_ (h.power hc)
  rw [← prod_const, prod_filter]
  apply prod_le_prod
  · intro j _
    split <;> linarith [h.q_pos, h.q_half]
  · intro j _
    split <;> linarith [h.q_pos]

/-- The constants relating the long cutoff to the geometric scales. -/
structure Cutoffs (c : Config) (ε : ℝ) (θ : Params) : Prop where
  scale : 2 * c.α ≤ ε
  base : (c.C₀:ℝ) ≤ θ.c0

theorem Cutoffs.ε_pos (h : Cutoffs c ε θ) : 0 < ε := by
  linarith [h.scale, c.α_pos]

theorem Cutoffs.base_le (h : Cutoffs c ε θ) (ht : Long ε θ d k) : c.C₀ ≤ k := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast ht.1
  have hn := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (by linarith : (1:ℝ) ≤ 2*d)
  have hh := ht.2.2
  unfold cutoff at hh
  have he : (c.C₀:ℝ) ≤ k := by linarith [h.base, mul_nonneg h.ε_pos.le hn]
  exact Nat.cast_le.mp he

theorem Cutoffs.twice_t (h : Cutoffs c ε θ) (hd : AtScale m d) (ht : Long ε θ d k) :
    2*c.t m ≤ k := by
  have he := ht.2.2
  unfold cutoff at he
  have hb : 2*(c.t m:ℝ) ≤ k := by
    linarith [θ.c0_min, c.t_le m, mul_le_mul_of_nonneg_right h.scale (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left hd.log_le h.ε_pos.le]
  exact_mod_cast hb

/-- On a large step at scale m, a pilot product exceeding the threshold
requires a failure of the selected-half condition below 2h. -/
theorem Tests.scaled (H : Tests c N slow p ξ) (hp : p^2 ≤ 1) (hq : Strong p q A)
    (hm : c.start ≤ m) (hd : AtScale m d) (hfit : Inside N x d k)
    (hk : 2 * c.t m ≤ k) (hs : k < 2 * c.h m → Halves c slow s m x d k) (b : Bool) :
    ap b d k x (profile q (favored s ξ)) ≤ (2:ℝ) ^ (-(A * k)) := by
  apply Balanced.ap_le _ hq
  by_cases h : k < 2*c.h m
  · exact H.medium hp hm hd hfit hk (hs h)
  · exact (H.large s hm hd hfit (le_of_not_gt h)).weaken (by linarith [sq_nonneg p])

/-- Enough data from the stages for one word. No stage signs need to
be checked when d is small or the word has length at least 2h. -/
def Needed (c : Config) (slow : ℕ → L) (s : Sign) (x d k : ℕ) : Prop :=
  ∀ m, c.start ≤ m → AtScale m d → k < 2 * c.h m → Halves c slow s m x d k

theorem Tests.long (H : Tests c N slow p ξ) (hp : p^2 ≤ 1) (hq : Strong p θ.p A)
    (hc : Cutoffs c ε θ) (ht : Long ε θ d k) (hfit : Inside N x d k)
    (hs : Needed c slow s x d k) (b : Bool) :
    ¬longFailure A b d k x (profile θ.p (favored s ξ)) := by
  apply not_lt_of_ge
  by_cases hd : d ≤ c.smallLimit
  · exact ((H.small s ht.1 hd hfit (hc.base_le ht)).weaken
      (show p^2/2048 ≤ p^2/1024 by linarith [sq_nonneg p])).ap_le hq b
  · obtain ⟨hm, hd'⟩ := scale_of_large (show 0 < c.start by have := c.start_large; omega)
      (lt_of_not_ge hd)
    exact H.scaled hp hq hm hd' hfit (hc.twice_t hd' ht) (hs _ hm hd') b

theorem window_inside (hfit : x + windowSpan d k ≤ N) {i : ℕ} (hi : i < d) :
    Inside N (x+i) d k := by
  intro j hj
  have he : i + j*d < k*d := by
    calc
      _ < d + j*d := Nat.add_lt_add_right hi _
      _ = (j+1)*d := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right d hj
  unfold windowSpan at hfit
  omega

theorem Tests.window (H : Tests c N slow p ξ) (hp : p^2 ≤ 1) (hq : Strong p θ.p A)
    (hA : 1 ≤ A) (hm : c.start ≤ m) (hd : AtScale m d)
    (hfit : x + windowSpan d k ≤ N) (hk : 2 * c.t m ≤ k)
    (hs : k < 2*c.h m → ∀ i < d, Halves c slow s m (x+i) d k) (b : Bool) :
    ¬windowFailure θ b d k x (profile θ.p (favored s ξ)) := by
  have he : (2:ℝ) ^ (-(A*k)) ≤ 1 / (2:ℝ)^k := by
    rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg k)]
  apply not_lt_of_ge
  unfold PilotTransfer.window
  calc
    _ ≤ ∑ _i ∈ range d, 1 / (2:ℝ)^k := by
      apply sum_le_sum
      intro i hi
      rw [← Nat.cast_add]
      exact (H.scaled hp hq hm hd (window_inside hfit (mem_range.mp hi)) hk
        (fun ht => hs ht i (mem_range.mp hi)) b).trans he
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) θ.c1_min)
        (by positivity)

#print axioms Balanced.ap_le
#print axioms Tests.scaled
#print axioms Tests.long
#print axioms Tests.window

end ForcedWord
