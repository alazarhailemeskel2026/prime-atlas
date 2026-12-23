import LongProgressionPacking

/-!
# The recursive contribution of the selected products

The estimate on one piece needs the induction hypothesis only on
strictly shorter windows with the enlarged mask. The sum uses
grouped packing at the new first term. The contraction constant is
fixed before the threshold K and before the induction coefficient.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotRegular
open scoped Classical
noncomputable section
namespace LongProgression

variable {H : Candidate} {I : Window} {A : ℤ → Prop} {θ : Params} {T D : Finset ℤ}
    {B : MaskInduction.Cells H 1} {S : Finset ℕ} {R : Selection B S}
    {L : Family} {F G : Profile → ℝ} {P : Profile} {a : ℤ} {K k d M : ℕ}
    {u : ℕ → Offer} {b : Bool} {g : ℤ → ℝ} {C : ℝ}

def Prior (θ : Params) (K : ℕ) (C : ℝ) (D : Finset ℤ) (P : Profile) (g : ℤ → ℝ)
    (b : Bool) (I : Window) : Prop :=
  ∀ J : Window, J.n < I.n → ∀ W, J.valid D W → ∀ m ≥ K, ∀ a' t,
    Run W m a' t → t ≤ J.n →
    J.mean P W b ≤ C * progCost θ m W.card * (J.move a').weight g

def constPart (θ : Params) (C : ℝ) (T : Finset ℤ) (k : ℕ) :=
  C * progCost θ k T.card * decay (front θ) k * shape.C

def factor (θ : Params) :=
  shape.C * (series (rate θ - packRate θ) * shape.C)

theorem term_nonneg (θ : Params) (k s : ℕ) : 0 ≤ progCost θ k s :=
  Real.rpow_nonneg (by norm_num) _

theorem factor_nonneg (θ : Params) : 0 ≤ factor θ :=
  mul_nonneg shape.pos.le (mul_nonneg (series_nonneg _) shape.pos.le)

theorem piece_bound {p : Piece} {v : Offer} (hv : Wins v θ M p.F T a k d)
    (hs : ∀ j ∈ p.slots, d ≤ (p.W j).n) (hi : I.valid D T)
    (hk : K ≤ k) (h : p.Inside shape I)
    (hc : 0 ≤ C) (hg : ∀ x, 1 ≤ g x) (ih : Prior θ K C D P g b I) :
    p.tests P b T ≤ constPart θ C T k *
      (decay (rate θ) v.b * (p.J.move (v.start a)).weight g) := by
  let W := maskSum T (supp p.F.H)
  have hu : ∑ j ∈ p.slots, (p.W j).mean P W b ≤ C * progCost θ v.m W.card *
      (shape.C * (p.J.move (v.start a)).weight g) := by
    calc
      _ ≤ ∑ j ∈ p.slots, C * progCost θ v.m W.card *
          ((p.W j).move (v.start a)).weight g :=
        sum_le_sum (fun j hj => ih _ (h.shorter j hj) _ (h.valid hi j hj)
          _ (hk.trans hv.length) _ _ hv.run (hv.step.trans (hs j hj)))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((h.cover.move _).weight hg)
          (mul_nonneg hc (term_nonneg _ _ _))
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p.F.H.size : (0:ℝ) ≤ _)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hv.saving
    (mul_nonneg hc (mul_nonneg shape.pos.le
      (Window.weight_nonneg hg (p.J.move (v.start a)))))
  unfold constPart
  convert h₁ using 1 <;> (try unfold W) <;> ring

theorem Prices.bill (h : Prices R L u θ M T a k d)
    (hi : I.valid D T) (hk : K ≤ k) (hc : 0 ≤ C)
    (ha : H.Admissible I.l I.n A) (hg : RegularAt F G (r₀ θ) P)
    (ih : Prior θ K C D P (orbit G P) b I) :
    L.bill P b T ≤ C * (factor θ * decay (front θ) k) *
      progCost θ k T.card * (I.move a).weight (orbit G P) := by
  have hp := sum_le_sum (s := L.ids) (fun i hi' =>
    piece_bound (h.wins i hi') (h.step i hi') hi hk (h.geo.inside ha i hi')
      hc hg.one_le ih)
  rw [← mul_sum] at hp
  refine hp.trans ?_
  have hq : 0 ≤ constPart θ C T k := mul_nonneg
    (mul_nonneg (mul_nonneg hc (term_nonneg _ _ _)) (decay_pos _ _).le) shape.pos.le
  refine (mul_le_mul_of_nonneg_left (h.sum ha hg) hq).trans ?_
  unfold factor constPart
  exact le_of_eq (by ring)

def Contract (θ : Params) (K : ℕ) :=
  ∀ k ≥ K, factor θ * decay (front θ) k ≤ 1/2

theorem contract (θ : Params) : ∃ K, Contract θ K := by
  have hp := factor_nonneg θ
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1/2:ℝ) / (factor θ + 1) by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
      (neg_neg_of_pos (front_pos θ)))
  refine ⟨K,?_⟩
  intro k hk
  have hq := mul_le_mul_of_nonneg_right
    (show factor θ ≤ factor θ + 1 from le_add_of_nonneg_right zero_le_one)
    (decay_pos (front θ) k).le
  refine hq.trans ?_
  rw [mul_comm,decay_pow]
  apply (le_div_iff₀ (by positivity : 0 < factor θ + 1)).mp
  exact (pow_le_pow_of_le_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (front_pos θ))).le
    hk).trans hK.le

theorem Prices.half (h : Prices R L u θ M T a k d)
    (hi : I.valid D T) (hk : K ≤ k) (hc : 0 ≤ C)
    (ha : H.Admissible I.l I.n A) (hg : RegularAt F G (r₀ θ) P)
    (ih : Prior θ K C D P (orbit G P) b I) (hK : Contract θ K) :
    L.bill P b T ≤ C/2 * progCost θ k T.card * (I.move a).weight (orbit G P) := by
  refine (h.bill hi hk hc ha hg ih).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (term_nonneg _ _ _)) (Window.weight_nonneg hg.one_le _))
  exact (mul_le_mul_of_nonneg_left (hK k hk) hc).trans (le_of_eq (by ring))

#print axioms piece_bound
#print axioms Prices.bill
#print axioms contract
#print axioms Prices.half
end LongProgression
