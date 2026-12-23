import SparsePenaltyPlan
import SparsePenaltyDisjoint
import SparsePenaltyScores
import Mathlib.Tactic.Ring

/-!
# Summing lengths and penalties on all runs

For any plan, the length of a run carrier is at most 1+(k+2D)δ.
The sum of all carrier lengths is at most the run count plus 2D³
times the original cut span. The sum of penalties with arbitrary
nonnegative prices bounded by T is at most the original span plus
2DT per run, even when the carriers themselves overlap.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]
variable {A : Finset ℤ} {s : ℤ} {a : P → ℕ} {θ δ : ℝ} {k : ℕ}

namespace Plan

variable (p : Plan A s a θ δ k) {u : Run P}

theorem charged (hu : u ∈ p.runs) :
    (u.sites A s a).card ≤ 1 + mass p.toll u.moving := by
  refine (p.traced hu).charged p.ends ?_ ?_ p.fits
  · exact Disjoint.mono_right (fun _ hx => mem_heavy.mpr (.inr (.inl hx))) (p.light hu)
  · exact Disjoint.mono_right (fun _ hx => mem_heavy.mpr (.inr (.inr hx))) (p.light hu)

theorem moving_card (hu : u ∈ p.runs) : u.moving.card ≤ k + 2 * D P := by
  have h := p.run_span hu
  exact u.moving_bound.trans (Nat.add_le_add_right (by omega) _)

/-- Formula sparse:interval with explicit parameters. -/
theorem sites_le (hu : u ∈ p.runs) :
    ((u.sites A s a).card : ℝ) ≤ 1 + ((k : ℝ) + ↑(2 * D P)) * δ := by
  have h : (mass p.toll u.moving : ℝ) ≤ (u.moving.card : ℝ) * δ := by
    rw [mass, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hx => p.toll_le hu hx
  refine (Nat.cast_le.mpr (p.charged hu)).trans ?_
  rw [Nat.cast_add, Nat.cast_one, ← Nat.cast_add]
  exact add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (p.moving_card hu)) p.threshold.le))

theorem toll_total : (∑ x, p.toll x) ≤ D P ^ 2 * p.span :=
  carrier_packing A s a p.ends.left p.ends.right (width_bound P)

/-- Formula sparse:total, with no asymptotic constants. -/
theorem sites_total :
    (∑ u ∈ p.runs, (u.sites A s a).card) ≤ p.runs.card + 2 * D P ^ 3 * p.span := by
  calc
    _ ≤ ∑ u ∈ p.runs, (1 + mass p.toll u.moving) := sum_le_sum fun _ hu => p.charged hu
    _ = p.runs.card + ∑ u ∈ p.runs, mass p.toll u.moving := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    _ ≤ p.runs.card + 2 * D P * (D P ^ 2 * p.span) :=
      Nat.add_le_add_left ((p.readable.mass_bound p.toll).trans
        (Nat.mul_le_mul_left _ p.toll_total)) _
    _ = _ := by ring

theorem cuts_total :
    (∑ u ∈ p.runs, cuts (loc A s a) (u.strand p.chain)) ≤ p.span :=
  strand_cuts p.ends.nested (loc_ordered A s a) p.readable.runs_separated

/-- Formula sparse:cost-sum. The price can depend on the actual length
    and position of each smaller carrier. -/
theorem penalty_total (fee : Run P → ℝ) {T : ℝ}
    (hfee : ∀ u ∈ p.runs, 0 ≤ fee u ∧ fee u ≤ T) :
    (∑ u ∈ p.runs, u.runPenalty A s a (fee u)) ≤
      (p.span : ℝ) + p.runs.card * (T * ↑(2 * D P)) := by
  calc
    _ ≤ ∑ u ∈ p.runs, ((cuts (loc A s a) (u.strand p.chain) : ℝ) + T * ↑(2 * D P)) :=
      sum_le_sum fun u hu => (p.traced hu).comparison p.ends.nested A s a
        (hfee u hu).1 (hfee u hu).2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum]
      exact add_le_add (Nat.cast_le.mpr p.cuts_total) le_rfl

/-- The width bound alone suffices on short runs. -/
theorem rank_bound (hu : u ∈ p.runs) :
    J u.parent.H * J u.moving ≤ D P ^ 2 * (u.sites A s a).card := by
  have h : J u.moving ≤ (u.sites A s a).card * D P :=
    (fitted_card (fun x => p.positive x.val) ((p.traced hu).fits p.fits)).trans
      (Nat.mul_le_mul_left _ (Run.width_bound_run u))
  exact (Nat.mul_le_mul u.parent.H_count_le_D h).trans (le_of_eq (by ring))

end Plan

#print axioms Plan.sites_le
#print axioms Plan.sites_total
#print axioms Plan.cuts_total
#print axioms Plan.penalty_total
#print axioms Plan.rank_bound
end SparsePenalty
