import LongProgressionPoint
import LongProgressionPlan

/-!
# Summing removals over centers

Each point has a charge whose expectation is bounded with the
original displaced reference. Active masses above the threshold are
partitioned by their dyadic band. The levels outside the charges
satisfy all hypotheses of the deterministic terminal selection.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open CarrierCount (dyadic dyadic_one)
open TransferConnect (allowance)
open scoped Classical
noncomputable section
namespace LongProgression

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν : ℝ}
    {P : Profile} {T D : Finset ℤ} {a u : ℤ} {q m M k d : ℕ} {z : Signs}
    {A : ℝ} {H : Candidate} {I : Window} {J : Finset H.carrier} {g : ℤ → ℝ}

structure Rows (S : DefectSystem) (Λ : Finset ℕ) (c ν : ℝ) (P : Profile)
    (T D : Finset ℤ) (a : ℤ) (q m M k d : ℕ) (A : ℝ) (I : Window) : Prop where
  inside : maskSites T I.l I.n ⊆ D
  length : I.n ≤ M
  narrow : (I.n:ℝ) ≤ M * ν
  level : 200 ≤ m
  exponent : ν ≤ 0.0001
  step : d ≤ q
  point : ∀ u ∈ I.points, Point S Λ c ν P T D a u q m M A (progCost S.θ k T.card)

def totals (S : DefectSystem) (Λ : Finset ℕ) (ν : ℝ) (P : Profile)
    (T : Finset ℤ) (a : ℤ) (q M k : ℕ) (I : Window) (z : Signs) :=
  ∑ u ∈ I.points, charge S Λ ν P T a q M (progCost S.θ k T.card) u z

def fee (A : ℝ) := allowance 0 * √A

theorem fee_nonneg (A : ℝ) : 0 ≤ fee A :=
  mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (CarrierCount.dyadic_pos _).le
    (series_nonneg _))) (Real.sqrt_nonneg _)

theorem shift_sum (I : Window) (a : ℤ) (g : ℤ → ℝ) :
    ∑ u ∈ I.points, g (u+a) = (I.move a).weight g := by
  unfold Window.weight
  apply sum_bij (fun u _ => u+a)
  · intro u hu
    simpa only [Window.mem_move,add_sub_cancel_right] using hu
  · intro u _ v _ he
    exact add_right_cancel he
  · intro v hv
    exact ⟨v-a,Window.mem_move.mp hv,sub_add_cancel v a⟩
  intro u _
  rfl

namespace Rows
variable (h : Rows S Λ c ν P T D a q m M k d A I)
include h

theorem nonneg (z : Signs) : 0 ≤ totals S Λ ν P T a q M k I z :=
  sum_nonneg fun _ hu => (h.point _ hu).nonneg z

theorem mean (hg : ∀ x, S.weight Λ (translate x P) ≤ g x) :
    siteMean P D (totals S Λ ν P T a q M k I) ≤
      fee A * progCost S.θ k T.card * (I.move a).weight g := by
  unfold totals
  rw [siteMean_sum,← shift_sum,mul_sum]
  exact sum_le_sum fun u hu => (h.point u hu).mean (hg (u+a))

theorem removed (ha : H.Admissible I.l I.n (masked T S.b z))
    (V : Finset (Finset H.carrier)) (hv : V ⊆ WeightedPoset.ideals H.carrier)
    (hq : ∀ J ∈ V, q^40 < activeMass H J)
    (hm : ∀ J ∈ V, marked S Λ ν P T a q M (progCost S.θ k T.card) z
      (center H J) (largest H J)) :
    (V.card:ℝ) ≤ totals S Λ ν P T a q M k I z := by
  have hmap : V.toSet.MapsTo (center H) I.points := by
    intro J _
    obtain ⟨hl, hu, _⟩ := ha (WeightedLevel.A H.carrier J.card) WeightedLevel.A_ideal
    exact Window.mem_points.mpr ⟨hl,hu⟩
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  refine sum_le_sum ?_
  intro u hu
  apply (h.point u hu).controls ha h.length h.narrow _ ((filter_subset _ _).trans hv)
    (fun J hJ => hq J (mem_filter.mp hJ).1)
  intro J hJ
  obtain ⟨hV,he⟩ := mem_filter.mp hJ
  exact ⟨he,he ▸ hm J hV⟩

theorem kept (ha : H.Admissible I.l I.n (masked T S.b z))
    (hJ : J ∈ WeightedPoset.ideals H.carrier)
    (hm : ¬marked S Λ ν P T a q M (progCost S.θ k T.card) z
      (center H J) (largest H J)) :
    ∃ j, Kept H J j S.θ T a k d P S.b z := by
  obtain ⟨hl,hu,_⟩ := ha (WeightedLevel.A H.carrier J.card) WeightedLevel.A_ideal
  have hp := h.point (center H J) (Window.mem_points.mpr ⟨hl,hu⟩)
  obtain ⟨hq,j,hj,ht,hk⟩ := hp.keep ha h.length h.narrow hJ rfl hm
  refine ⟨j,ht,h.level.trans hj,(Nat.pow_le_pow_left h.step 25).trans hq,?_,?_,?_,hk.good⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat,dyadic] using hk.eligible
  · simpa only [Nat.cast_pow,Nat.cast_ofNat,dyadic] using hk.size
  have he := hk.small.trans (Real.rpow_le_rpow_of_exponent_le (dyadic_one j)
    (h.exponent.trans (by norm_num : (0.0001:ℝ) ≤ 0.0005)))
  simpa only [Nat.cast_pow,Nat.cast_ofNat,dyadic,LevelProduct.J] using he

end Rows

#print axioms Rows.mean
#print axioms Rows.removed
#print axioms Rows.kept
end LongProgression
