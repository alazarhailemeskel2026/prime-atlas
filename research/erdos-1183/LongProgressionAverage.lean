import LongProgressionSplit
import LongProgressionRetained

/-!
# Averaging the progression induction step

All three terms are measured on one common finite sign domain.
The coefficient is chosen uniformly beforehand, leaving half its value
for the recursive contribution. This argument handles zero attained
size separately so no existence of a feasible candidate is assumed.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotRegular
open scoped Classical
noncomputable section
namespace LongProgression

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν : ℝ} {I : Window}
    {P : Profile} {T D E : Finset ℤ} {a : ℤ} {q m M k d K d₀ : ℕ}
    {A C C₀ : ℝ} {G : Profile → ℝ}

def cost (A C₀ : ℝ) := 2 * (6*C₀ + fee A + error shape)

theorem cost_ge (A : ℝ) (hc : 0 ≤ C₀) : C₀ ≤ LongProgression.cost A C₀ := by
  unfold LongProgression.cost
  linarith only [fee_nonneg A,error_nonneg,hc]

theorem pointwise (hK : Ready S.θ K) (hi : I.valid E T) (hq : 2 ≤ q)
    (hn : q^41 < I.n) (ht : Run T k a d) (hk : K ≤ k) (hc : 0 ≤ C)
    (hg : RegularAt (S.weight Λ) G (r₀ S.θ) P)
    (ih : Prior S.θ K C E P (orbit G P) S.b I)
    (h : Rows S Λ c ν P T D a q m M k d A I) (z : Signs) :
    (maskMax T I.l I.n S.b z:ℝ) ≤ direct (tiny I q hi.2.1 hq) T S.b z +
      totals S Λ ν P T a q M k I z +
      (error shape + C/2) * progCost S.θ k T.card * (I.move a).weight (orbit G P) := by
  rcases Nat.eq_zero_or_pos (maskMax T I.l I.n S.b z) with hz | hp
  · rw [hz,Nat.cast_zero]
    exact add_nonneg (add_nonneg (direct_nonneg _ _ _ _) (h.nonneg z))
      (mul_nonneg (mul_nonneg (add_nonneg error_nonneg (div_nonneg hc (by norm_num)))
        (term_nonneg _ _ _)) (Window.weight_nonneg hg.one_le _))
  obtain ⟨H,ha,hopt⟩ := idealMax_attained hp
  obtain ⟨Y,hy,he,hs⟩ := h.split ha hi.2.1 hq hn
  have hw := retained hK hi hk ht hc ha hg ih hy hs
  unfold maskMax
  rw [← hopt]
  exact he.trans (add_le_add le_rfl hw)

theorem average (hK : Ready S.θ K) (hi : I.valid E T) (hq : 2 ≤ max d₀ d)
    (hn : (max d₀ d)^41 < I.n) (ht : Run T k a d) (hk : K ≤ k)
    (hm : Moderate S Λ P K d₀ C₀ (orbit G P)) (hc₀ : 0 ≤ C₀) (hc : LongProgression.cost A C₀ ≤ C)
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p)
    (hb : I.n ≤ 2*S.R+1) (hs : apSpan d k ≤ 2*S.R+1) (hr : d^100 ≤ S.R)
    (hg : RegularAt (S.weight Λ) G (r₀ S.θ) P)
    (ih : Prior S.θ K C E P (orbit G P) S.b I)
    (h : Rows S Λ c ν P T D a (max d₀ d) m M k d A I) :
    I.mean P T S.b ≤ C * progCost S.θ k T.card * (I.move a).weight (orbit G P) := by
  have hp : ∀ x, 0 ≤ P x ∧ P x ≤ 1 := fun x =>
    ⟨S.θ.p_pos.le.trans (hP x).1,(hP x).2.trans (sub_le_self _ S.θ.p_pos.le)⟩
  have hC := hc₀.trans ((cost_ge A hc₀).trans hc)
  have hw := siteMean_mono (f := fun z => (maskMax T I.l I.n S.b z:ℝ))
    (g := fun z => direct (tiny I (max d₀ d) hi.2.1 hq) T S.b z +
      totals S Λ ν P T a (max d₀ d) M k I z +
      (error shape + C/2) * progCost S.θ k T.card * (I.move a).weight (orbit G P))
    hp D (pointwise hK hi hq hn ht hk hC hg ih h)
  rw [maskMean_enlarge P S.b h.inside,siteMean_add,siteMean_add,siteMean_const] at hw
  have hd := direct_bound hm hc₀ hg.one_le ht hk hi.2.1 hq hn hb hs hr h.inside
  have he := h.mean (g := orbit G P) hg.dominates
  refine hw.trans ((add_le_add (add_le_add hd he) le_rfl).trans ?_)
  rw [← add_mul,← add_mul,← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (term_nonneg _ _ _)) (Window.weight_nonneg hg.one_le _)
  unfold LongProgression.cost at hc
  linarith only [hc]

#print axioms cost_ge
#print axioms pointwise
#print axioms average
end LongProgression
