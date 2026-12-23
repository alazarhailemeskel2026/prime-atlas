import GeoLabelCutoff
import GeoLabelCover

/-!
# Bit budgets for geometric incidence

A finite cover costs b bits if its size is at most 2^b. The estimates
below keep all multiplicative constants explicit, then absorb the
polynomial factors into the m^0.30 and m^0.80 bounds. We use base-two
logarithms and real exponents throughout.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Real Finset

noncomputable section

variable {α β γ : Type*} {P : α → Prop} {f : α → β} {g : α → γ}
variable {b e : ℝ} {m : ℕ}

def Bits (P : α → Prop) (f : α → β) (b : ℝ) : Prop :=
  ∃ n : ℕ, Cost P f n ∧ (n:ℝ) ≤ (2:ℝ)^b

namespace Bits

theorem bound (h : Bits P f b) (he : b ≤ e) : Bits P f e := by
  obtain ⟨n, hn, h'⟩ := h
  exact ⟨n, hn, h'.trans (rpow_le_rpow_of_exponent_le (by norm_num) he)⟩

theorem determines (h : Bits P f b)
    (hf : ∀ a, P a → ∀ c, P c → f a = f c → g a = g c) : Bits P g b := by
  obtain ⟨n, hn, h'⟩ := h
  exact ⟨n, hn.determines hf, h'⟩

theorem restrict {Q : α → Prop} (h : Bits P f b) (hq : ∀ a, Q a → P a) :
    Bits Q f b := by
  obtain ⟨n, hn, h'⟩ := h
  exact ⟨n, hn.restrict hq, h'⟩

theorem pair (h : Bits P f b) (h' : Bits P g e) :
    Bits P (fun a => (f a, g a)) (b+e) := by
  obtain ⟨n, hn, hx⟩ := h
  obtain ⟨s, hs, hy⟩ := h'
  refine ⟨_, hn.pair hs, ?_⟩
  rw [Nat.cast_mul, rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul hx hy (Nat.cast_nonneg _) (by positivity)

/-- Flooring the common upper bound gives one finite size witness
even if the initial witnesses vary between fibers. -/
theorem uniform (h : Bits P f b) : Cost P f ⌊(2:ℝ)^b⌋₊ := by
  obtain ⟨n, hn, hx⟩ := h
  exact hn.bound (Nat.le_floor hx)

theorem branch (h : Bits P f b)
    (hg : ∀ w, Bits (fun a => P a ∧ f a = w) g e) : Bits P g (b+e) := by
  obtain ⟨n, hn, hx⟩ := h
  refine ⟨_, hn.branch (fun w => (hg w).uniform), ?_⟩
  rw [Nat.cast_mul, rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul hx (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)

theorem product {ι : Type*} [Fintype ι] {B : ι → Type*} {v : α → ∀ i, B i} {u : ι → ℝ}
    (h : ∀ i, Bits P (fun a => v a i) (u i)) :
    Bits P v (∑ i, u i) := by
  refine ⟨_, dependent_cover (v:=v) (u:=fun i => ⌊(2:ℝ)^(u i)⌋₊)
    (fun i => (h i).uniform), ?_⟩
  rw [Nat.cast_prod, rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.floor_le (by positivity))

theorem constant (h : ∀ a, P a → ∀ c, P c → f a = f c) : Bits P f 0 :=
  ⟨_, Cost.single h, by simp⟩

theorem of_power {n : ℕ} (hm : 1 ≤ m) (h : Cost P f (m^n)) :
    Bits P f ((n:ℝ) * logb 2 m) := by
  refine ⟨_, h, ?_⟩
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [Nat.cast_pow, ← logb_pow, rpow_logb (by norm_num) (by norm_num) (by positivity)]

theorem of_count (hm : 1 ≤ m) (h : Cost P f m) : Bits P f (logb 2 m) := by
  simpa using of_power (n:=1) hm (by simpa using h : Cost P f (m^1))

theorem card_image [DecidableEq β] (h : Bits P f b)
    (S : Finset α) (hS : ∀ a ∈ S, P a) :
    ((S.image f).card:ℝ) ≤ (2:ℝ)^b := by
  obtain ⟨n, hn, hx⟩ := h
  exact (Nat.cast_le.mpr (hn.card_image S hS)).trans hx

end Bits

/-- A simple base-two logarithm majorant used also for the low alphabet. -/
theorem log_power {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 200 * x^(0.01:ℝ) := by
  have hb : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hx (0.01:ℝ))
  rw [log_rpow hx] at h
  rw [logb, div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  exact le_trans (by linarith only [h]) (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 200 * x^(0.01:ℝ)))

def recordBits (m : ℕ) (A B : ℝ) :=
  A * (m:ℝ)^(0.25:ℝ) * logb 2 m + B * (logb 2 m)^2

theorem row_bits {A B : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    recordBits m A B ≤ (200*A + 40000*B) * (m:ℝ)^(0.30:ℝ) := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le h₁
  have hl := log_power hp
  have hu : (m:ℝ)^(0.25:ℝ) * logb 2 m ≤ 200 * (m:ℝ)^(0.30:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ (m:ℝ)^(0.25:ℝ))).trans
    rw [mul_left_comm, ← rpow_add hp]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h₁ (by norm_num)) (by norm_num)
  have hv : (logb 2 m)^2 ≤ 40000 * (m:ℝ)^(0.30:ℝ) := by
    apply (pow_le_pow_left₀ (logb_nonneg (by norm_num) h₁) hl 2).trans
    rw [mul_pow, sq ((m:ℝ)^(0.01:ℝ)), ← rpow_add hp]
    exact mul_le_mul (by norm_num) (rpow_le_rpow_of_exponent_le h₁ (by norm_num))
      (by positivity) (by norm_num)
  unfold recordBits
  linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

#print axioms Bits.branch
#print axioms Bits.product
#print axioms Bits.card_image
#print axioms row_bits

end
end GeoLabel
