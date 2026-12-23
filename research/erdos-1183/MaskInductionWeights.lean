import MaskInductionBase

/-!
# All shifts and bounded overlap

An original shift a is fixed while applying packing, then summed.
New support points may depend on the piece. At fixed support size z,
select a maximizing new point for each piece and this fixed a. This
costs a factor z and needs only the packing bound for one projection
per piece. No cardinality of the original mask enters the constant.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction
variable {g : ℤ → ℝ}

private theorem union_cost {ι : Type} (S : Finset ι) (U : ι → Finset ℤ)
    (f : ℤ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S.biUnion U, f x ≤ ∑ i ∈ S, ∑ x ∈ U i, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h : (∑ x ∈ U i ∪ S.biUnion U, f x) + (∑ x ∈ U i ∩ S.biUnion U, f x) =
        (∑ x ∈ U i, f x) + ∑ x ∈ S.biUnion U, f x := sum_union_inter
    have hn : 0 ≤ ∑ x ∈ U i ∩ S.biUnion U, f x := sum_nonneg fun x _ => hf x
    linarith

theorem total_sum_le (hg : ∀ x, 1 ≤ g x) (I : Window) (T U : Finset ℤ) :
    I.total g (maskSum T U) ≤
      ∑ a ∈ T, ∑ e ∈ U, ((I.move e).move a).weight g := by
  refine (union_cost T (fun a => U.image (fun e => a + e))
    (fun x => (I.move x).weight g) (fun _ => Window.weight_nonneg hg _)).trans ?_
  apply sum_le_sum
  intro a _
  rw [sum_image (fun _ _ _ _ h => add_left_cancel h)]
  exact sum_le_sum fun e _ => by rw [Window.move_move, add_comm e a]

/-- Windows inside a moving interval, with bounded pointwise multiplicity. -/
structure Cover (S : Finset ℕ) (W : ℕ → Window) (J : Window) (L : ℝ) : Prop where
  inside : ∀ i ∈ S, (W i).points ⊆ J.points
  count : ∀ x : ℤ, ((S.filter fun i => x ∈ (W i).points).card : ℝ) ≤ L

namespace Cover
variable {S : Finset ℕ} {W : ℕ → Window} {J : Window} {L : ℝ}
    (hc : Cover S W J L)
include hc

theorem weight (hg : ∀ x, 1 ≤ g x) :
    ∑ i ∈ S, (W i).weight g ≤ L * J.weight g := by
  have he : ∀ i ∈ S, (W i).weight g =
      ∑ x ∈ J.points, if x ∈ (W i).points then g x else 0 := by
    intro i hi
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hc.inside i hi)]
    rfl
  rw [sum_congr rfl he, sum_comm, Window.weight, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc.count x) (zero_le_one.trans (hg x))

theorem move (a : ℤ) : Cover S (fun i => (W i).move a) (J.move a) L := by
  refine ⟨fun i hi => Window.move_subset (hc.inside i hi) _, ?_⟩
  intro x
  simp only [Window.mem_move]
  exact hc.count (x-a)

theorem total (hg : ∀ x, 1 ≤ g x) (T : Finset ℤ) :
    ∑ i ∈ S, (W i).total g T ≤ L * J.total g T := by
  unfold Window.total
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun a _ => (hc.move a).weight hg

end Cover

/-- The projection form of the packing estimate. For each original
    translation a, the new shifts are chosen independently by piece. -/
def Packed (S : Finset ℕ) (J : ℕ → Window) (U : ℕ → Finset ℤ)
    (I : Window) (g : ℤ → ℝ) (M : ℝ) : Prop :=
  ∀ a : ℤ, ∀ e : ℕ → ℤ, (∀ i ∈ S, e i ∈ U i) →
    ∑ i ∈ S, (((J i).move (e i)).move a).weight g ≤ M * (I.move a).weight g

namespace Packed
variable {S : Finset ℕ} {J : ℕ → Window} {U : ℕ → Finset ℤ}
    {I : Window} {M : ℝ} (hp : Packed S J U I g M)
include hp

theorem anchor {e : ℕ → ℤ} (he : ∀ i ∈ S, e i ∈ U i) :
    ∑ i ∈ S, ((J i).move (e i)).weight g ≤ M * I.weight g := by
  simpa only [Window.move_zero] using hp 0 e he

theorem fixed_shift (a : ℤ) {z : ℕ} (hz : ∀ i ∈ S, (U i).card = z)
    (hn : ∀ i ∈ S, (U i).Nonempty) :
    ∑ i ∈ S, ∑ e ∈ U i, (((J i).move e).move a).weight g ≤
      z * (M * (I.move a).weight g) := by
  let f := fun i e => (((J i).move e).move a).weight g
  have sel : ∀ i, ∃ e, i ∈ S → e ∈ U i ∧ ∀ x ∈ U i, f i x ≤ f i e := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨e, he, hm⟩ := (U i).exists_max_image (f i) (hn _ hi)
      exact ⟨e, fun _ => ⟨he, hm⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose e he using sel
  calc
    _ ≤ ∑ i ∈ S, z * f i (e i) := by
      apply sum_le_sum
      intro i hi
      have h := sum_le_sum (s := U i) (f := f i) (g := fun _ => f i (e i)) (he i hi).2
      rw [sum_const, nsmul_eq_mul, hz i hi] at h
      exact h
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hp a e (fun i hi => (he i hi).1)) (Nat.cast_nonneg _)

theorem original_shifts (hg : ∀ x, 1 ≤ g x) (T : Finset ℤ)
    {z : ℕ} (hz : ∀ i ∈ S, (U i).card = z) (hn : ∀ i ∈ S, (U i).Nonempty) :
    ∑ i ∈ S, (J i).total g (maskSum T (U i)) ≤ z * M * I.total g T := by
  refine (sum_le_sum (s := S) (fun i _ => total_sum_le hg (J i) T (U i))).trans ?_
  rw [sum_comm, Window.total, mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_assoc]
  exact hp.fixed_shift a hz hn

end Packed
#print axioms total_sum_le
#print axioms Cover.total
#print axioms Packed.fixed_shift
#print axioms Packed.original_shifts
end MaskInduction
