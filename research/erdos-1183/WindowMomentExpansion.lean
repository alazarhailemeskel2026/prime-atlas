import WindowMomentLaw

/-!
# Fixed lists and the sum of all replacements

For each word of one fixed list, the nonnegative terms in its upper
bound consist of deterministic scalar costs and products of retained
factors. A choice of one term for each word is made by the algebraic
expansion. It cannot depend on any of the random outcomes. We use
the local product estimate for a single stage, conditionally on that
stage's incoming history. The final upper bound is the product of
the per-word sums of scalar costs, times one factor per stage.

The last theorem includes a separate conditional comparison for the
sentinels. It retains the good event only until all pointwise upper
bounds have been applied.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

variable {Ω H J A : Type} {t : ℕ}

/-- A nonnegative sum for every word, fixed before sampling the signs.
A branch with zero cost can be padded by unit factors. -/
structure Terms (Ω J A : Type) (t : ℕ) where
  cost : Fin t → A → ℝ
  factor : Fin t → A → J → Ω → ℝ
  cost_nonneg : ∀ i a, 0 ≤ cost i a

namespace Terms

variable [Fintype A] {V : Terms Ω J A t} {stages : Finset J} {μ : Law Ω}

def price (V : Terms Ω J A t) (i : Fin t) : ℝ := ∑ a, V.cost i a

def value (V : Terms Ω J A t) (stages : Finset J) (i : Fin t) (w : Ω) : ℝ :=
  ∑ a, V.cost i a * ∏ j ∈ stages, V.factor i a j w

/-- A single-stage product for the predetermined choice b. -/
def layer (V : Terms Ω J A t) (b : Fin t → A) (j : J) (w : Ω) : ℝ :=
  ∏ i, V.factor i (b i) j w

theorem price_nonneg (V : Terms Ω J A t) (i : Fin t) : 0 ≤ V.price i :=
  sum_nonneg fun a _ => V.cost_nonneg i a

theorem expand (V : Terms Ω J A t) (stages : Finset J) (w : Ω) :
    (∏ i, V.value stages i w) =
      ∑ b : Fin t → A, (∏ i, V.cost i (b i)) * ∏ j ∈ stages, V.layer b j w := by
  unfold value layer
  rw [Fintype.prod_sum (κ := fun _ : Fin t => A)]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib, prod_comm (s := univ) (t := stages)]

variable [LinearOrder J] {msg : J → Ω → H} {D : J → ℝ}

/-- The conditional bound is imposed on one stage at a time. Earlier
outputs determine eligibility through msg. No one-step estimate is
conditioned on the good event. -/
structure Valid (V : Terms Ω J A t) (μ : Law Ω) (stages : Finset J)
    (msg : J → Ω → H) (D : J → ℝ) : Prop where
  bound_nonneg : ∀ j ∈ stages, 0 ≤ D j
  nonneg : ∀ i a j, j ∈ stages → ∀ w ∈ μ.support, 0 ≤ V.factor i a j w
  known : ∀ i a j, j ∈ stages → ∀ k ∈ stages, k < j →
    μ.Observed (msg j) (V.factor i a k)
  single : ∀ b j, j ∈ stages → μ.GivenLE (msg j) (V.layer b j) (fun _ => D j)

theorem Valid.value_nonneg (hv : V.Valid μ stages msg D)
    (i : Fin t) {w : Ω} (hw : w ∈ μ.support) : 0 ≤ V.value stages i w :=
  sum_nonneg fun a _ => mul_nonneg (V.cost_nonneg i a)
    (prod_nonneg fun j hj => hv.nonneg i a j hj w hw)

omit [Fintype A] in
theorem Valid.integrate (hv : V.Valid μ stages msg D) (b : Fin t → A) :
    μ.expect (fun w => ∏ j ∈ stages, V.layer b j w) ≤ ∏ j ∈ stages, D j := by
  refine μ.reverse_product stages msg (V.layer b) D hv.bound_nonneg ?_ ?_ (hv.single b)
  · intro j hj w hw
    exact prod_nonneg fun i _ => hv.nonneg i (b i) j hj w hw
  · intro j hj k hk hkj
    exact Law.observe_prod (F := fun i => V.factor i (b i) k)
      fun i _ => hv.known i (b i) j hj k hk hkj

theorem Valid.total (hv : V.Valid μ stages msg D) :
    μ.expect (fun w => ∏ i, V.value stages i w) ≤
      (∏ j ∈ stages, D j) * ∏ i, V.price i := by
  simp_rw [V.expand]
  rw [Law.sum_expect, mul_comm]
  unfold price
  rw [Fintype.prod_sum (κ := fun _ : Fin t => A) V.cost, sum_mul]
  apply sum_le_sum
  intro b _
  rw [Law.scale]
  exact mul_le_mul_of_nonneg_left (hv.integrate b)
    (prod_nonneg fun i _ => V.cost_nonneg _ _)

/-- The sentinel comparison is conditional on the stage history h.
The deterministic replacements apply on E. After expansion we can drop
its indicator by positivity before integrating any stage. -/
theorem Valid.good_product {K : Type} (hv : V.Valid μ stages msg D)
    {h : Ω → K} {E : Ω → Prop} {raw : Ω → ℝ} {Y : Fin t → Ω → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (he : μ.Observed h (ind E))
    (hs : μ.GivenLE h raw (fun w => B * ∏ i, Y i w))
    (hy : ∀ w ∈ μ.support, E w → ∀ i, 0 ≤ Y i w ∧ Y i w ≤ V.value stages i w) :
    μ.expect (fun w => ind E w * raw w) ≤
      B * (∏ j ∈ stages, D j) * ∏ i, V.price i := by
  refine (hs.on_event he).trans ?_
  calc
    _ ≤ μ.expect (fun w => B * ∏ i, V.value stages i w) := by
      apply Law.mono
      intro w hw
      by_cases hE : E w
      · simp only [ind, if_pos hE, one_mul]
        exact mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => (hy w hw hE i).1)
          (fun i _ => (hy w hw hE i).2)) hB
      · simp only [ind, if_neg hE, zero_mul]
        exact mul_nonneg hB (prod_nonneg fun i _ => hv.value_nonneg i hw)
    _ ≤ _ := by
      rw [Law.scale, mul_assoc B]
      exact mul_le_mul_of_nonneg_left hv.total hB

end Terms

#print axioms Terms.expand
#print axioms Terms.Valid.good_product

end WindowMoment
