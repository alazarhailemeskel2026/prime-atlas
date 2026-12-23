import LocalDeletionMarkersRaw

/-!
# Translating slow-record estimates into marker parameters

The inputs are in bits. The cutoff depends on b, c, the implied constant
K in the slow-record estimates and the requested positive fraction β.
Each word has length at least b c m. A discarded anchor costs one site.
A light row uses only k/(4M) positions, rounded down. The explicit
palette contains floor(2^(0.03 c m)) colors.
-/

set_option autoImplicit false
open Finset Filter
open scoped Classical Topology
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data

open Scale

structure Constants where
  b : ℝ
  c : ℝ
  K : ℝ
  hb : 0 < b
  hc : 0 < c
  hK : 0 ≤ K

/-- The designated stage and the final balance stage, on a log₂ scale. -/
def target (n : ℕ) := ⌊(994/1000 : ℝ) * Real.logb 2 n⌋₊
def balance (n : ℕ) := ⌊(90/100 : ℝ) * Real.logb 2 n⌋₊

def bits (z : ℝ) := (2:ℝ) ^ z
def remTerm (x : ℝ) := x ^ (975/1000:ℝ)
def mult (x : ℝ) := x ^ (4/100:ℝ)
def segment (x : ℝ) := x ^ (8/10:ℝ)

theorem bits_eq (z : ℝ) : bits z = Real.exp (Real.log 2 * z) :=
  Real.rpow_def_of_pos (by norm_num) _

theorem bits_pos (z : ℝ) : 0 < bits z := by
  rw [bits_eq]
  exact Real.exp_pos _

theorem bits_mono : Monotone bits := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem target_le {n : ℕ} (h : 1 ≤ (n:ℝ)) :
    (target n : ℝ) ≤ (994/1000) * Real.logb 2 n :=
  Nat.floor_le (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h))

theorem log_factor {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, x + 1 ≤ Real.exp (r * x) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx h
  simp only [Real.rpow_one,neg_mul,Real.exp_neg,← div_eq_mul_inv] at h
  linarith [(div_lt_iff₀ (Real.exp_pos _)).mp h]

theorem steps : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.logb 2 x * (94/1000) := by
  filter_upwards [eventually_ge_atTop (Real.exp (12 * Real.log 2))] with x hx
  have h := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at h
  rw [Real.logb,div_mul_eq_mul_div,le_div_iff₀ log_two]
  linarith [log_two]

theorem stage_gap {n : ℕ} (h : 1 ≤ Real.logb 2 n * (94/1000)) :
    balance n < target n := by
  have hl : 0 ≤ Real.logb 2 n := by linarith
  have h0 := Nat.floor_le (show 0 ≤ (90/100 :ℝ) * Real.logb 2 n by linarith)
  apply Nat.le_floor
  rw [Nat.cast_succ]
  unfold balance
  linarith

namespace Constants

variable (p : Constants)

def a := min (p.b * p.c / 8) (Real.log 2 * p.c / 2)
def C := max (Real.log 2 * (102/100 * p.c + 1) + 1) (Real.log 2 * p.K + 1)
def whole (x : ℝ) := bits (102/100 * p.c * x + remTerm x)
def pairCount (x : ℝ) := bits (2/100 * p.c * x + remTerm x)
def palette (x : ℝ) := bits (3/100 * p.c * x)
def lower (x : ℝ) := p.c * x - p.K * x ^ (3/4:ℝ)

theorem pos : 0 < p.a :=
  lt_min (div_pos (mul_pos p.hb p.hc) (by norm_num)) (half_pos (mul_pos log_two p.hc))

theorem cost_pos : 0 ≤ p.C :=
  (add_nonneg (mul_nonneg log_two.le p.hK) zero_le_one).trans (le_max_right _ _)

theorem a_word : p.a ≤ p.b * p.c / 8 := min_le_left _ _
theorem a_bits : p.a ≤ Real.log 2 * p.c / 2 := min_le_right _ _

/-- These deterministic conditions hold simultaneously above one cutoff. -/
structure Ready (x : ℝ) : Prop where
  one : 1 ≤ x
  floor_error : 1 ≤ p.b * p.c / 8 * light x
  base : p.c / 2 * x ≤ p.lower x
  color : (x+1) * p.pairCount x ≤ p.palette x
  stages : 1 ≤ Real.logb 2 x * (94/1000)

theorem prepared : ∀ᶠ x : ℝ in atTop, p.Ready x := by
  have hd : 0 < p.c / 200 := div_pos p.hc (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    dominate_const (show (0:ℝ) < 96/100 by norm_num) 1
      (show 0 < p.b * p.c / 8 from p.pos.trans_le p.a_word),
    dominate (show (3/4:ℝ) < 1 by norm_num) p.K (half_pos p.hc),
    dominate (show (975/1000:ℝ) < 1 by norm_num) 1 hd,
    log_factor (mul_pos log_two hd),steps] with x hx hf hb hp hl hs
  rw [Real.rpow_one] at hb hp
  refine ⟨hx,hf,by unfold lower; linarith,?_,hs⟩
  refine (mul_le_mul_of_nonneg_right hl (bits_pos _).le).trans ?_
  rw [palette,bits_eq,bits_eq,← Real.exp_add]
  refine Real.exp_monotone ?_
  rw [mul_assoc (Real.log 2), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ log_two.le
  unfold remTerm
  linarith

theorem cutoff : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.Ready n :=
  eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually p.prepared)

variable {p} {x B : ℝ}

theorem Ready.length (h : p.Ready x) : p.a * x + 1 ≤ p.b * p.c * x := by
  have h1 : light x ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h.one
      (show (96/100:ℝ) ≤ 1 by norm_num)
  have h2 := h.floor_error.trans (mul_le_mul_of_nonneg_left h1 (p.pos.le.trans p.a_word))
  linarith [mul_le_mul_of_nonneg_right p.a_word (zero_le_one.trans h.one)]

theorem Ready.minimum (h : p.Ready x) (hb : p.lower x ≤ B) :
    p.a * x ≤ Real.log 2 * B := by
  have h1 := mul_le_mul_of_nonneg_right p.a_bits (zero_le_one.trans h.one)
  linarith [mul_le_mul_of_nonneg_left (h.base.trans hb) log_two.le]

theorem Ready.colors (h : p.Ready x) (hb : p.lower x ≤ B) :
    p.palette x ≤ Real.exp (Real.log 2 * B / 4) := by
  rw [palette,bits_eq]
  have hn : 0 ≤ p.c * x := mul_nonneg p.hc.le (zero_le_one.trans h.one)
  apply Real.exp_monotone
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [h.base.trans hb]) log_two.le

theorem Ready.overhead (h : p.Ready x) :
    max 1 x * p.whole x ≤ Real.exp (p.C * x) := by
  have hs : remTerm x ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h.one
      (show (975/1000:ℝ) ≤ 1 by norm_num)
  have hm : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [max_eq_right h.one,whole,bits_eq]
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_monotone
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans h.one))
  linarith [mul_le_mul_of_nonneg_left hs log_two.le]

theorem Ready.small (h : p.Ready x) :
    mult x * bits (p.K * segment x) ≤ Real.exp (p.C * light x) := by
  have hs : segment x ≤ light x :=
    Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)
  have hm : mult x ≤ light x :=
    Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)
  have h0 : 0 ≤ light x := Real.rpow_nonneg (zero_le_one.trans h.one) _
  have hh : mult x ≤ Real.exp (light x) := by linarith [Real.add_one_le_exp (light x)]
  rw [bits_eq]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_monotone
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  linarith [mul_le_mul_of_nonneg_left hs (mul_nonneg log_two.le p.hK)]

theorem Ready.sized (h : p.Ready x) {k M r : ℕ}
    (hk : p.b * p.c * x ≤ k) (hM : 0 < M) (hm : (M:ℝ) ≤ mult x)
    (hr : k / (4 * M) ≤ r) : p.a * light x ≤ r := by
  have ht : k < (r+1) * (4*M) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * M)).mp (Nat.lt_succ_of_le hr)
  have ht' : (k:ℝ) < ((r:ℝ)+1) * (4*(M:ℝ)) := by exact_mod_cast ht
  have hv := (hk.trans_lt ht').trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤4))
      (by positivity))
  have hx := zero_lt_one.trans_le h.one
  have he : light x * mult x = x := by
    rw [light,mult,← Real.rpow_add hx,show (96/100:ℝ) + 4/100 = 1 by norm_num,Real.rpow_one]
  have hg : p.b * p.c / 4 * light x < (r:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hx.le (4/100:ℝ))
    change p.b * p.c / 4 * light x * mult x < ((r:ℝ)+1) * mult x
    rw [mul_assoc, he]
    linarith
  have ht'' := mul_le_mul_of_nonneg_right p.a_word (Real.rpow_nonneg hx.le (96/100:ℝ))
  change p.a * light x ≤ p.b * p.c / 8 * light x at ht''
  linarith [h.floor_error]

#print axioms cutoff
#print axioms Ready.sized

end Constants
end Data
end Marker
end LocalDeletion
end
