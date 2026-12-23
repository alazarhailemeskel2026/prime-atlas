import SentinelSwapProjection

/-!
# Exponential tails for two independent uniform words

The product identity is proved by two finite distributive expansions.
For an upper test count distinct letters whose value is in the pair
in at least one copy. For a lower test count letters that take the
specified value in both copies. These counts have independent indicators
over letters under the unconditioned law used by the separation lemma.
The same exponential Markov bound treats both directions.
-/

set_option autoImplicit false
open Finset Real SentinelSwap
open scoped Classical
noncomputable section

namespace ForcedWord
namespace Mixture

variable {V G : Type} [Fintype V] [Fintype G]

/-- Two independent uniform symbols at one letter. -/
def point (G : Type) [Fintype G] : Finset (G × G) := univ ×ˢ univ

private theorem sum_pairs (f : V → G × G → ℝ) :
    (∑ r ∈ System.world V G, ∏ v, f v (r.1 v, r.2 v)) =
      ∏ v, ∑ z ∈ point G, f v z := by
  simp only [System.world, point, sum_product]
  rw [Fintype.prod_sum (κ := fun _ : V => G)]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum (κ := fun _ : V => G)]

theorem mean_pairs [Nonempty G] (S : Finset V) (g : G × G → ℝ) :
    mean (System.world V G) (fun r => ∏ v ∈ S, g (r.1 v, r.2 v)) =
      mean (point G) g ^ S.card := by
  let f : V → G × G → ℝ := fun v z => if v ∈ S then g z else 1
  have he (r : Pair V G) :
      (∏ v ∈ S, g (r.1 v, r.2 v)) = ∏ v, f v (r.1 v, r.2 v) := by
    simp only [f, ← prod_filter, filter_mem_eq_inter, univ_inter]
  have hc : ((System.world V G).card:ℝ) = ∏ _v : V, ((point G).card:ℝ) := by
    simpa only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] using
      (sum_pairs (fun _ : V => fun _ : G × G => 1))
  have hn : ((point G).card:ℝ) ≠ 0 :=
    (card_pos_real (show (point G).Nonempty from univ_nonempty.product univ_nonempty)).ne'
  unfold mean
  simp_rw [he]
  rw [sum_pairs, hc, ← prod_div_distrib, ← prod_const]
  have ht (v : V) : ((∑ z ∈ point G, f v z) / (point G).card) =
      if v ∈ S then ((∑ z ∈ point G, g z) / (point G).card) else 1 := by
    by_cases hv : v ∈ S
    · simp only [f, hv, if_true]
    · simp only [f, hv, if_false, sum_const, nsmul_eq_mul, mul_one, div_self hn]
  simp_rw [ht]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter]

/-- Number of distinct letters meeting a one-letter test. -/
def hits (S : Finset V) (P : G × G → Prop) (r : Pair V G) : ℝ :=
  ((S.filter fun v => P (r.1 v, r.2 v)).card:ℝ)

def tilt (P : G × G → Prop) (t : ℝ) (z : G × G) : ℝ :=
  if P z then exp t else 1

omit [Fintype V] [Fintype G] in
theorem tilt_identity (S : Finset V) (P : G × G → Prop) (r : Pair V G) (t : ℝ) :
    (∏ v ∈ S, tilt P t (r.1 v, r.2 v)) = exp (t * hits S P r) := by
  unfold tilt hits
  rw [← prod_filter, prod_const, ← exp_nat_mul, mul_comm]

variable [Nonempty G]

theorem tilt_mean (P : G × G → Prop) (t : ℝ) :
    mean (point G) (tilt P t) =
      1 + (exp t - 1) * prob (point G) P := by
  have hn := (card_pos_real (show (point G).Nonempty from
    univ_nonempty.product univ_nonempty)).ne'
  have he (z : G × G) : tilt P t z = 1 + (if P z then exp t - 1 else 0) := by
    unfold tilt
    split <;> ring
  unfold mean
  simp_rw [he]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, add_div, div_self hn, prob_eq, ← mul_div_assoc, mul_comm _ (exp t - 1)]

/-- The event can be any subset of the indicated tilted tail. -/
theorem tail (S : Finset V) (P : G × G → Prop) (t a b : ℝ)
    (D : Pair V G → Prop) (hD : ∀ r, D r → a ≤ t * hits S P r)
    (h : mean (point G) (tilt P t) ≤ exp b) :
    prob (System.world V G) D ≤ exp (S.card * b - a) := by
  have hn : ∀ z, 0 ≤ tilt P t z := by
    intro z
    unfold tilt
    split <;> positivity
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ = (∑ _r ∈ (System.world V G).filter D, exp a) / (System.world V G).card := by
      rw [prob_eq, sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
    _ ≤ mean (System.world V G) (fun r => exp (t * hits S P r)) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine (sum_le_sum fun r hr => exp_monotone (hD r (mem_filter.mp hr).2)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
    _ = mean (point G) (tilt P t) ^ S.card := by
      simp_rw [← tilt_identity]
      exact mean_pairs _ _
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (mean_nonneg _ hn) h _

def either (g h : G) (z : G × G) : Prop :=
  (z.1 = g ∨ z.1 = h) ∨ (z.2 = g ∨ z.2 = h)

def twice (g : G) (z : G × G) : Prop := z = (g,g)

def rate (G : Type) [Fintype G] : ℝ := 1 / (Fintype.card G:ℝ)

theorem rate_pos (G : Type) [Fintype G] [Nonempty G] : 0 < rate G :=
  one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

omit [Nonempty G] in
theorem single (g : G) :
    prob (univ : Finset G) (fun x => x = g) = rate G := by
  have he : ((univ : Finset G).filter fun x => x = g) = {g} := by ext x; simp
  rw [prob_eq, he, card_singleton, card_univ, Nat.cast_one, rate]

theorem either_prob (g h : G) : prob (point G) (either g h) ≤ 4 * rate G := by
  let P : G → Prop := fun x => x = g ∨ x = h
  have hu : prob univ P ≤ 2 * rate G := by
    refine (prob_union univ (fun x => x = g) (fun x => x = h)).trans_eq ?_
    rw [single, single, two_mul]
  refine (prob_union (point G) (fun z => P z.1) (fun z => P z.2)).trans ?_
  unfold point
  rw [prob_fst _ univ_nonempty P, prob_snd univ_nonempty _ P]
  linarith

omit [Nonempty G] in
theorem twice_prob (g : G) : prob (point G) (twice g) = rate G ^ 2 := by
  have he : ((point G).filter (twice g)) = {(g,g)} := by
    ext z
    simp [twice, point]
  rw [prob_eq, he, card_singleton, point, card_product, card_univ,
    Nat.cast_one, Nat.cast_mul, rate, div_pow, one_pow, sq]

theorem upper_tilt (g h : G) {t : ℝ} (ht : exp t * (4 * rate G) ≤ 1) :
    mean (point G) (tilt (either g h) t) ≤ exp (log 2) := by
  rw [tilt_mean, exp_log (by norm_num : (0:ℝ) < 2)]
  linarith [prob_nonneg (point G) (either g h),
    mul_le_mul_of_nonneg_left (either_prob g h) (exp_pos t).le]

theorem lower_tilt (g : G) :
    mean (point G) (tilt (twice g) (-1)) ≤ exp (-(rate G ^ 2) / 2) := by
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  rw [tilt_mean, twice_prob]
  refine le_trans ?_ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (rate G))]

#print axioms mean_pairs
#print axioms tail
#print axioms upper_tilt
#print axioms lower_tilt

end Mixture
end ForcedWord
