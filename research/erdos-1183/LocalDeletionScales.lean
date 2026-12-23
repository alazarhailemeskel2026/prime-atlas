import LocalDeletionGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summing marker charges across scales

Use the summable comparison (x+1)⁻¹ − (x+2)⁻¹. All estimates here are
uniform over finite supports and have no dependence on the number of
stages or records. Growth estimates are stated using natural exponentials.
-/

set_option autoImplicit false
open Finset Filter
open scoped Classical Topology
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Scale

/-- A positive sequence of total mass one. -/
def step (x : ℝ) := 1 / (x + 1) - 1 / (x + 2)

theorem step_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ step x :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem step_sum (N : ℕ) : (∑ i ∈ range N, step i) = 1 - 1 / (N + 1 : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,step,show (n:ℝ)+1+1 = n+2 by ring]
    ring

/-- Any real power is eventually dominated by a positive multiple
of a strictly larger power. -/
theorem dominate {a b B : ℝ} (hab : a < b) (A : ℝ) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop, A * x ^ a ≤ B * x ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually
    (eventually_ge_atTop (A / B))
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with x hx hx0
  have h : A ≤ B * x ^ (b-a) := by
    rw [mul_comm]
    exact (div_le_iff₀ hB).mp hx
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx0.le _)).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add hx0,sub_add_cancel]

theorem dominate_const {b B : ℝ} (hb : 0 < b) (A : ℝ) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop, A ≤ B * x ^ b := by
  simpa only [Real.rpow_zero,mul_one] using dominate hb A hB

/-- The same tail estimate absorbs an extra linear factor in the charge. -/
theorem damp {p A d : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, A * x * Real.exp (-(x ^ p)) ≤ d * step x := by
  have hz : Tendsto (fun x : ℝ => 6 * A * (x ^ (3:ℕ) * Real.exp (-(x ^ p))))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / p) 1 zero_lt_one).comp
      (tendsto_rpow_atTop hp)
    have ha := ht.const_mul (6*A)
    rw [mul_zero] at ha
    apply ha.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply, ← Real.rpow_mul hx.le,
      mul_div_cancel₀ _ hp.ne', neg_one_mul]
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  filter_upwards [eventually_ge_atTop (1:ℝ),hz.eventually (gt_mem_nhds hd)] with x hx h
  have hp1 : 0 < x + 1 := by linarith
  have hp2 : 0 < x + 2 := by linarith
  have he : step x = 1 / ((x+1)*(x+2)) := by
    rw [step,div_sub_div _ _ hp1.ne' hp2.ne']
    congr 1
    ring
  have hx0 : 0 ≤ x := by linarith
  have ha : 0 ≤ A * x * Real.exp (-(x ^ p)) :=
    mul_nonneg (mul_nonneg hA hx0) (Real.exp_pos _).le
  have hh : (x+1)*(x+2) ≤ 6*x^2 := by
    refine (mul_le_mul (show x+1 ≤ 2*x by linarith)
      (show x+2 ≤ 3*x by linarith) hp2.le (by linarith)).trans_eq ?_
    ring
  rw [he,← mul_div_assoc,mul_one,le_div_iff₀ (mul_pos hp1 hp2)]
  refine (mul_le_mul_of_nonneg_left hh ha).trans ?_
  exact le_trans (le_of_eq (by ring)) h.le

/-- Regroup arbitrary finite data by their integer scales. -/
theorem sum_budget {I : Type} (A : Finset I) (m : I → ℕ) (w : I → ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ j, (∑ i ∈ A with m i = j, w i) ≤ d * step j) :
    (∑ i ∈ A, w i) ≤ d := by
  let n := A.sup m + 1
  have hm : Set.MapsTo m A (range n) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := m) hi))
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [← mul_sum,step_sum]
  exact mul_le_of_le_one_right hd (sub_le_self _ (one_div_nonneg.mpr
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)))

/-- Through a fixed letter, the logarithmic count W is offset by a log
cost of at least W+x^p. A fixed linear prefactor is allowed. -/
theorem by_count {I : Type} (A : Finset I) (w : I → ℝ)
    {W x p K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (hN : (A.card:ℝ) ≤ Real.exp W)
    (h : ∀ i ∈ A, w i ≤ K * x * Real.exp (-(W + x ^ p))) :
    (∑ i ∈ A, w i) ≤ K * x * Real.exp (-(x ^ p)) := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hN
    (mul_nonneg (mul_nonneg hK hx) (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, show W + -(W + x ^ p) = -(x ^ p) by ring]

#print axioms damp
#print axioms sum_budget

end Scale
end Marker
end LocalDeletion
end

/-!
# Choosing one scale cutoff for all marker estimates

For numerical estimates use natural exponentials. Write a m for the
lower length bound on full records off the anchor, a m^0.96 for light
rows, and a m for a lower bound on the natural logarithm of a matrix
class size bound. The parameter a can be decreased to meet all three.
C bounds the logarithms of the three incidence counts after division by
the corresponding powers of the scale.
-/

set_option autoImplicit false
open Finset Filter
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Scale

def light (x : ℝ) := x ^ (96/100:ℝ)
def first (x : ℝ) := Real.log 2 * x ^ (1/4:ℝ)
def loss (x : ℝ) := Real.log 2 * x ^ (997/1000:ℝ)
def error (x : ℝ) := Real.log 2 * x ^ (975/1000:ℝ)
def need (x : ℝ) := x ^ (998/1000:ℝ)
def amount (P : Parameters) (a x : ℝ) := (a * P.η) * x ^ (999006/1000000:ℝ)
def saving (P : Parameters) (a x : ℝ) := amount P a x / 18

/-- Simultaneous numerical conditions at one scale. -/
structure Large (P : Parameters) (a C x : ℝ) : Prop where
  one : 1 ≤ x
  level : need x ≤ amount P a x / 4
  gap : 2 * loss x + saving P a x + 2 ≤ amount P a x / 9
  gain : C * x + x ≤ Real.exp (first x) * saving P a x
  ceiling : first x + loss x + 2 * Real.log 2 ≤ 3 / 4 * (a * x)
  margin : error x + Real.log 2 ≤ loss x
  upper : P.R⁻¹ * x * Real.exp (-(light x)) ≤ P.τ / 4 * step x
  supply : P.η⁻¹ * x * Real.exp (-x) ≤ P.τ / 2 * step x

theorem log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem amount_pos {P : Parameters} {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    0 < amount P a x := mul_pos (mul_pos ha P.eta_pos)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx) _)

theorem eventually_large (P : Parameters) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, Large P a C x := by
  let g := a * P.η
  have hg : 0 < g := mul_pos ha P.eta_pos
  have hg4 : 0 < g / 4 := by linarith
  have hg36 : 0 < g / 36 := by linarith
  have hg18 : 0 < Real.log 2 * (g / 18) := mul_pos log_two (by linarith)
  have ha4 : 0 < a / 4 := by linarith
  have hl2 : 0 < Real.log 2 / 2 := half_pos log_two
  have hh := damp (show (0:ℝ) < 96/100 by norm_num)
    (inv_pos.mpr P.R_pos).le (show 0 < P.τ/4 by linarith [P.tau_pos])
  have hs := damp (show (0:ℝ) < 1 by norm_num)
    (inv_pos.mpr P.eta_pos).le (half_pos P.tau_pos)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    dominate (show (998/1000:ℝ) < 999006/1000000 by norm_num) 1 hg4,
    dominate (show (997/1000:ℝ) < 999006/1000000 by norm_num) (2 * Real.log 2) hg36,
    dominate_const (show (0:ℝ) < 999006/1000000 by norm_num) 2 hg36,
    dominate (show (1:ℝ) < 1/4 + 999006/1000000 by norm_num) (C+1) hg18,
    dominate (show (1/4:ℝ) < 1 by norm_num) (Real.log 2) ha4,
    dominate (show (997/1000:ℝ) < 1 by norm_num) (Real.log 2) ha4,
    dominate_const (show (0:ℝ) < 1 by norm_num) (2 * Real.log 2) ha4,
    dominate (show (975/1000:ℝ) < 997/1000 by norm_num) (Real.log 2) hl2,
    dominate_const (show (0:ℝ) < 997/1000 by norm_num) (Real.log 2) hl2,
    hh,hs] with x hx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [Real.rpow_one] at h4 h5 h6 h7 h11
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_, h10, h11⟩
  · unfold need amount
    dsimp only [g] at h1
    linarith
  · unfold loss saving amount
    dsimp only [g] at h2 h3
    linarith
  · have hl : first x ≤ Real.exp (first x) := by linarith [Real.add_one_le_exp (first x)]
    have hn : 0 ≤ saving P a x := div_nonneg (amount_pos ha hx).le (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hn)
    rw [Real.rpow_add (lt_of_lt_of_le zero_lt_one hx)] at h4
    unfold first saving amount
    dsimp only [g] at h4
    linarith
  · unfold first loss
    linarith
  · unfold error loss
    linarith

theorem cutoff (P : Parameters) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Large P a C n :=
  eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (eventually_large P ha C))

/-- The sum of the two ceiling contributions fits the target, including
the color-class multiplicity and the error in the record count. -/
theorem Large.combine {P : Parameters} {a C x b n r : ℝ}
    (h : Large P a C x) (hb : a*x ≤ b) (hn : n ≤ Real.exp (b / 4))
    (hr : r ≤ Real.exp (b + error x)) :
    n * ⌈Real.exp (first x)⌉₊ + r * Real.exp (-(2 * loss x)) ≤ Real.exp (b - loss x) := by
  have hl : 1 ≤ Real.exp (first x) := Real.one_le_exp_iff.mpr
    (mul_nonneg log_two.le (Real.rpow_nonneg (zero_le_one.trans h.one) _))
  have hc : (⌈Real.exp (first x)⌉₊:ℝ) ≤ Real.exp (Real.log 2 + first x) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (first x)).le]
  have h1 : n * ⌈Real.exp (first x)⌉₊ ≤ Real.exp (b - loss x - Real.log 2) := by
    refine (mul_le_mul hn hc (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_monotone (by linarith [h.ceiling])
  have h2 : r * Real.exp (-(2 * loss x)) ≤ Real.exp (b - loss x - Real.log 2) := by
    refine (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_monotone (by linarith [h.margin])
  rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)] at h1 h2
  linarith

#print axioms cutoff
#print axioms Large.combine

end Scale
end Marker
end LocalDeletion
end
