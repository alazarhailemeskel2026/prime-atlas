import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fourth-power scale sums

Indices in this file are roots j of retained exponents j^4. A nonnegative
price with bounded difference from 4 c j^3 has total c u up to an explicit
multiple of u^(3/4) on the initial segment ending at any real u ≥ 1. The
upper estimate applies also to any subset. The two instances are the
prices s log₂ Q and s log₂ F at the scales of Section 11.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset Real
noncomputable section

/-- Per-scale prices in bits. -/
def price (s : ℕ) (Q : ℕ → ℕ) (j : ℕ) : ℝ := (s:ℝ) * logb 2 (Q j)

structure Profile (first : ℕ) (c C : ℝ) (p : ℕ → ℝ) : Prop where
  rate : 0 ≤ c
  error : 0 ≤ C
  nonneg : ∀ j, first ≤ j → 0 ≤ p j
  upper : ∀ j, first ≤ j → p j ≤ 4*c*(j:ℝ)^3 + C
  lower : ∀ j, first ≤ j → 4*c*(j:ℝ)^3 ≤ p j + C

/-- The lower and upper prime interval as a condition on the real size. -/
def PrimeInterval (first s : ℕ) (c : ℝ) (Q : ℕ → ℕ) : Prop :=
  ∀ j, first ≤ j → (2:ℝ)^(4*c*(j:ℝ)^3 / s) ≤ Q j ∧
    (Q j : ℝ) ≤ (2:ℝ)^(1+4*c*(j:ℝ)^3 / s)

variable {first s : ℕ} {c C u : ℝ} {Q F : ℕ → ℕ} {p : ℕ → ℝ}

theorem PrimeInterval.profile (h : PrimeInterval first s c Q) (hs : 0 < s) (hc : 0 ≤ c) :
    Profile first c s (price s Q) := by
  have hs' : 0 < (s:ℝ) := by positivity
  have hb : (1:ℝ) < 2 := by norm_num
  have hl (j : ℕ) (hj : first ≤ j) : 4*c*(j:ℝ)^3 ≤ price s Q j := by
    have h₁ := logb_le_logb_of_le hb (by positivity) (h j hj).1
    rw [logb_rpow (by norm_num) (by norm_num)] at h₁
    rw [price,mul_comm (s:ℝ)]
    exact (div_le_iff₀ hs').mp h₁
  refine ⟨hc,hs'.le,fun j hj => (by positivity : 0 ≤ 4*c*(j:ℝ)^3).trans (hl j hj),
    ?_,fun j hj => (hl j hj).trans (le_add_of_nonneg_right hs'.le)⟩
  intro j hj
  have hq : 0 < (Q j : ℝ) := lt_of_lt_of_le (by positivity) (h j hj).1
  have h₁ := logb_le_logb_of_le hb hq (h j hj).2
  rw [logb_rpow (by norm_num) (by norm_num)] at h₁
  apply (mul_le_mul_of_nonneg_left h₁ hs'.le).trans_eq
  rw [mul_add,mul_one,mul_div_cancel₀ _ hs'.ne',add_comm]

theorem Profile.hundredth (h : Profile first c s (price s Q))
    (hF : ∀ j, first ≤ j → 0 < F j ∧ F j ^ 100 ≤ Q j ∧ Q j < (F j + 1) ^ 100) :
    Profile first (c/100) (2*s) (price s F) := by
  have hb : (1:ℝ) < 2 := by norm_num
  have hf (j : ℕ) (hj : first ≤ j) : 1 ≤ (F j:ℝ) := by
    exact_mod_cast (hF j hj).1
  have hc := h.rate
  have hs : 0 ≤ (s:ℝ) := by positivity
  refine ⟨by positivity,by positivity,fun j hj =>
    mul_nonneg hs (logb_nonneg hb (hf j hj)),?_,?_⟩
  · intro j hj
    have hp := zero_lt_one.trans_le (hf j hj)
    have hz : (F j:ℝ)^100 ≤ Q j := by exact_mod_cast (hF j hj).2.1
    have hl := logb_le_logb_of_le hb (by positivity) hz
    rw [logb_pow] at hl
    have hh := (mul_le_mul_of_nonneg_left hl hs).trans (h.upper j hj)
    push_cast at hh
    unfold price
    linarith
  · intro j hj
    have hp := zero_lt_one.trans_le (hf j hj)
    have hq : 0 < (Q j:ℝ) := by
      have hz : (F j:ℝ)^100 ≤ Q j := by exact_mod_cast (hF j hj).2.1
      exact lt_of_lt_of_le (by positivity) hz
    have hu : (Q j:ℝ) ≤ (2*(F j:ℝ))^100 := by
      have hz : (Q j:ℝ) < ((F j:ℝ)+1)^100 := by exact_mod_cast (hF j hj).2.2
      exact hz.le.trans (pow_le_pow_left₀ (by positivity) (by linarith [hf j hj]) _)

    have hl := logb_le_logb_of_le hb hq hu
    rw [logb_pow,logb_mul (by norm_num) hp.ne',logb_self_eq_one hb] at hl
    have hh := mul_le_mul_of_nonneg_left hl hs
    have h₁ := h.lower j hj
    push_cast at hh
    unfold price at h₁ ⊢
    linarith

theorem cubic_sum (c : ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), 4*c*(j:ℝ)^3) = c*(n:ℝ)^2*((n:ℝ)+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

/-- Integer roots with j^4 ≤ u for real u. -/
def fourthCap (u : ℝ) : ℕ := ⌊u^(1/4:ℝ)⌋₊

/-- A finite supply of independent coordinates through exponent L-1. -/
def index {L : ℕ} (hL : 0 < L) (j : ℕ) : Fin L := ⟨j % L,Nat.mod_lt _ hL⟩

theorem index_val {L j : ℕ} (hL : 0 < L) (hj : j < L) :
    (index hL j).val = j := Nat.mod_eq_of_lt hj

theorem fourthCap_pow (j : ℕ) : fourthCap ((j^4:ℕ):ℝ) = j := by
  rw [fourthCap,Nat.cast_pow,← rpow_natCast_mul (by positivity),
    show ((4:ℕ):ℝ)*(1/4) = 1 by norm_num,rpow_one,Nat.floor_natCast]

private theorem root_fourth (hu : 0 ≤ u) : (u^(1/4:ℝ))^4 = u := by
  rw [← rpow_mul_natCast hu,show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num,rpow_one]

private theorem root_cubed (hu : 0 ≤ u) : (u^(1/4:ℝ))^3 = u^(3/4:ℝ) := by
  rw [← rpow_mul_natCast hu,show (1/4:ℝ)*((3:ℕ):ℝ) = 3/4 by norm_num]

theorem le_fourthCap {j : ℕ} (hu : 0 ≤ u) :
    j ≤ fourthCap u ↔ (j:ℝ)^4 ≤ u := by
  rw [fourthCap,Nat.le_floor_iff (by positivity)]
  constructor
  · intro h
    exact (pow_le_pow_left₀ (by positivity) h 4).trans_eq (root_fourth hu)
  · intro h
    have ht := rpow_le_rpow (by positivity) h (by norm_num : 0 ≤ (1/4:ℝ))
    rwa [← rpow_natCast_mul (by positivity), show ((4:ℕ):ℝ)*(1/4) = 1 by norm_num,
      rpow_one] at ht

private theorem cubic_window (hu : 1 ≤ u) :
    let n : ℝ := fourthCap u
    u - 4*u^(3/4:ℝ) ≤ n^2*(n+1)^2 ∧
    n^2*(n+1)^2 ≤ u + 3*u^(3/4:ℝ) ∧
    n+1 ≤ 2*u^(3/4:ℝ) := by
  let r := u^(1/4:ℝ)
  let n : ℝ := fourthCap u
  have hu' := zero_le_one.trans hu
  have hr : 1 ≤ r := Real.one_le_rpow hu (by norm_num)
  have hn : n ≤ r := Nat.floor_le (zero_le_one.trans hr)
  have hm : r < n + 1 := Nat.lt_floor_add_one r
  have hr₁ : r^4 = u := root_fourth hu'
  have hr₂ : r^3 = u^(3/4:ℝ) := root_cubed hu'
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hr₀ := zero_le_one.trans hr
  have hr₃ := pow_le_pow_right₀ hr (by decide : 2 ≤ 3)
  have hr₄ : r ≤ r^3 := le_self_pow₀ hr (by decide)
  constructor
  · have he : (r-1)^4 ≤ n^2*(n+1)^2 := by
      have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr hr) (show r-1 ≤ n by linarith) 4
      have h₂ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hn₀ (show n ≤ n+1 by linarith) 2) (sq_nonneg n)
      linarith
    change _ ≤ n^2*(n+1)^2
    linarith [sq_nonneg (2*r-1),sq_nonneg r]
  constructor
  · have h := mul_le_mul (pow_le_pow_left₀ hn₀ hn 2)
      (pow_le_pow_left₀ (by positivity : 0 ≤ n+1) (show n+1 ≤ r+1 by linarith) 2)
      (sq_nonneg _) (sq_nonneg _)
    change n^2*(n+1)^2 ≤ _
    linarith
  · change n+1 ≤ _
    linarith

namespace Profile
variable {J : Finset ℕ} (h : Profile first c C p)
include h

theorem sum_le (hu : 1 ≤ u) (hJ : ∀ j ∈ J, first ≤ j ∧ (j:ℝ)^4 ≤ u) :
    ∑ j ∈ J, p j ≤ c*u + (3*c+2*C)*u^(3/4:ℝ) := by
  have h₀ := zero_le_one.trans hu
  have hp := h.rate
  have hC := h.error
  have hs : J ⊆ range (fourthCap u + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_fourthCap h₀).mpr (hJ j hj).2))
  apply (sum_le_sum (fun j hj => h.upper j (hJ j hj).1)).trans
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
  rw [sum_add_distrib,cubic_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  obtain ⟨_,hu₁,hu₂⟩ := cubic_window hu
  linarith [mul_le_mul_of_nonneg_left hu₁ hp,mul_le_mul_of_nonneg_right hu₂ hC]

theorem sum_ge (hu : 1 ≤ u) (hJ : ∀ j, j ∈ J ↔ first ≤ j ∧ (j:ℝ)^4 ≤ u) :
    c*u - (4*c+2*(4*c*(first:ℝ)^3+C))*u^(3/4:ℝ) ≤ ∑ j ∈ J, p j := by
  have h₀ := zero_le_one.trans hu
  have hp := h.rate
  have hC := h.error
  let K := 4*c*(first:ℝ)^3+C
  have hK : 0 ≤ K := by unfold K; positivity
  let A := range (fourthCap u+1)
  let q (j : ℕ) := if first ≤ j then p j else 0

  have he : ∑ j ∈ A, q j = ∑ j ∈ J, p j := by
    have hf : A.filter (first ≤ ·) = J := by
      ext j
      rw [mem_filter,hJ]
      simp only [A,mem_range,Nat.lt_succ_iff,le_fourthCap h₀,and_comm]
    rw [← hf,sum_filter]
  have hb (j : ℕ) : 4*c*(j:ℝ)^3 ≤ q j + K := by
    by_cases hj : first ≤ j
    · rw [show q j = p j by simp [q,hj]]
      exact (h.lower j hj).trans (add_le_add le_rfl
        (le_add_of_nonneg_left (by positivity : 0 ≤ 4*c*(first:ℝ)^3)))
    · have hz : (j:ℝ) ≤ first := by exact_mod_cast (le_of_not_ge hj)
      have h₁ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hz 3) (by positivity : 0 ≤ 4*c)
      simp only [q,hj,if_false,zero_add,K]
      exact h₁.trans (le_add_of_nonneg_right hC)
  have h₁ := sum_le_sum (fun j (_ : j ∈ A) => hb j)
  rw [sum_add_distrib,he,sum_const,nsmul_eq_mul] at h₁
  unfold A at h₁
  rw [cubic_sum,card_range,Nat.cast_add,Nat.cast_one] at h₁
  obtain ⟨hl,_,hu₂⟩ := cubic_window hu
  change c*u-(4*c+2*K)*u^(3/4:ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_right hu₂ hK]

end Profile

#print axioms PrimeInterval.profile
#print axioms Profile.hundredth
#print axioms Profile.sum_le
#print axioms Profile.sum_ge

end
end MatrixLabel
