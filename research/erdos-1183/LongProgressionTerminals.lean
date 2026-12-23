import LongProgressionPlan

/-!
# Charging the discarded and the recursive top bands

For an arbitrary positive real charging coefficient at least twelve,
charge discarded identifiers by padding and the rest by tests of the
moving product plus the same local error. Only the ambient admissibility,
the retained level conditions and the reference membership are used.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace LongProgression

variable {H : Candidate} {i j k d : ℕ} {B : Cells H 1} {S : Finset ℕ}
    {R : Selection B S} {I : Window} {J : Finset H.carrier}
    {Y : Finset (Finset H.carrier)} {θ : Params}
    {P : Profile} {T : Finset ℤ} {a : ℤ} {b : Bool} {w : Signs}

def error (c : Scale) := c.C * (98 + 4) * series errorRate

namespace Plan
variable {Z : Schedule R} (h : Plan Z Y θ T a k d P b w) {c : Scale}
include h

theorem lower (hi : i ∈ Z.ids) (hm : Z.mode i = .recursive) :
    (Z.scale i:ℝ)^(0.2:ℝ) ≤ (Z.grid i).length := by
  unfold Grid.length
  split
  · exact (h.recursing hi hm).2.trans (Nat.cast_le.mpr (le_max_left _ _))
  · change _ ≤ (((Z.scale i)^2:ℕ):ℝ)
    rw [Nat.cast_pow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (Z.scale_large i).le (by norm_num)

theorem tested (hi : i ∈ Z.ids) (hm : Z.mode i = .recursive)
    (ha : H.Admissible I.l I.n (masked T b w)) (ht : a ∈ T) :
    Tested H (R.bottom i) (R.top i) (R.cell i).H (R.mobile i)
      (Z.ideals i) I (Z.grid i) (Z.scale i) a T P b w := by
  refine ⟨h.chosen hi,ha,rfl,rfl,?_,?_,ht,?_,?_,?_⟩
  · change Z.padding i ≤ (Z.scale i)^2
    rw [h.pad]
    exact (show 1 ≤ 2 by decide).trans (Z.large_sq i)
  · exact (Real.rpow_le_rpow_of_exponent_le (Z.scale_large i).le
      (by norm_num : (0.09:ℝ) ≤ 0.2)).trans (h.lower hi hm)
  · intro K hK
    have hk := (h.assigned i hi K hK).2.2
    exact hk.top.active hk.big hk.small
  · exact fun K hK => (h.assigned i hi K hK).2.2.small
  exact fun K hK => (h.assigned i hi K hK).2.2.good

theorem charge (hi : i ∈ Z.ids)
    (ha : H.Admissible I.l I.n (masked T b w)) (ht : a ∈ T) (hc : 12 ≤ c.C) :
    ((Z.ideals i).card:ℝ) ≤ c.C * progCost θ k T.card * Z.errors.item errorRate i +
      if Z.mode i = .recursive then (Z.atId i).tests P b T else 0 := by
  obtain ⟨K,hK⟩ := h.nonempty _ hi
  obtain ⟨_,hat,hk⟩ := h.assigned _ hi K hK
  have he : ((Z.scale i):ℝ)^(-0.001:ℝ) ≤ progCost θ k T.card := hk.eligible
  split
  · rename_i hm
    exact (h.tested hi hm ha ht).unpadded he Z.errors rfl hc (Z.charge_length i)
      (Z.atId i) (h.actual _ (h.used hi)) rfl rfl
  rename_i hm
  rw [add_zero]
  have hr : (Z.length i:ℝ) < (Z.scale i:ℝ)^(0.2:ℝ) := by
    by_contra hn
    exact hm (by rw [h.mode,stage,if_neg hn])
  rw [Schedule.length,Z.grid_base] at hr
  simp only [Nat.cast_add,Nat.cast_one] at hr
  have hp : (Z.scale i:ℝ)^(0.95:ℝ) ≤ R.pad i := by
    apply Band.terminal_pad (h.used hi) hat (h.terminal _ hi) hk.big hk.small
    rw [h.band _ hi]
    linarith [Nat.cast_nonneg (α := ℝ) (R.band i)]
  refine (h.chosen hi).discard (fun J hJ => (h.assigned i hi J hJ).2.2.small)
    ((by decide : 1 ≤ 2).trans (Z.large i)) hr.le Z.errors rfl he
    (le_trans (by norm_num) hc) (hp.trans (Nat.cast_le.mpr ?_))
  exact Nat.le_add_left _ _

theorem local_errors (ha : H.Admissible I.l I.n (masked T b w)) :
    Z.errors.cost errorRate ≤ (98 + 4) * series errorRate * I.n := by
  have hh : Z.errors.Local 98 I.n := by
    apply R.local_charges Z.errors h.used ha (fun i _ => R.mobile_le i) ?_ ?_ (by norm_num)
    · intro i _
      change 1 + R.pad i ≤ 1 + 2 * R.pad i
      omega
    intro j
    left
    intro i hi
    obtain ⟨hs,hj⟩ := mem_filter.mp hi
    exact (h.band i hs).symm.le.trans hj.le
  exact hh.cost_bound ha (by unfold errorRate; norm_num) (by norm_num)

theorem counted (ha : H.Admissible I.l I.n (masked T b w)) (ht : a ∈ T)
    (hc : 12 ≤ c.C) :
    (Y.card:ℝ) ≤ error c * progCost θ k T.card * I.n +
      (Z.family .recursive).bill P b T := by
  have h₀ : 0 ≤ progCost θ k T.card := Real.rpow_nonneg (by norm_num) _
  calc
    (Y.card:ℝ) ≤ ∑ i ∈ Z.ids, ((Z.ideals i).card:ℝ) := by
      exact_mod_cast (card_le_card h.covered).trans card_biUnion_le
    _ ≤ ∑ i ∈ Z.ids, (c.C * progCost θ k T.card * Z.errors.item errorRate i +
        if Z.mode i = .recursive then (Z.atId i).tests P b T else 0) :=
      sum_le_sum fun _ hi => h.charge hi ha ht hc
    _ = c.C * progCost θ k T.card * Z.errors.cost errorRate +
        (Z.family .recursive).bill P b T := by
      rw [sum_add_distrib,← mul_sum,← sum_filter]
      rfl
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      refine (mul_le_mul_of_nonneg_left (h.local_errors ha)
        (mul_nonneg c.pos.le h₀)).trans ?_
      exact le_of_eq (by unfold error; ring)

end Plan

#print axioms Plan.lower
#print axioms Plan.charge
#print axioms Plan.counted
end LongProgression
