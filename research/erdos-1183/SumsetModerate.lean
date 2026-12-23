import SumsetModerateLow
import SumsetModerateLeaves
import MaskBandModerate

/-!
# The deterministic moderate progression bound

On the successful observation fix an arbitrary candidate for the
original mask. The low-activity part is counted directly. For
the other levels, the primary and secondary band sums combine
terminal product prices and one central pool per initial cell.
This yields a uniform bound times the progression cost and the
length of the original interval.

The hypotheses on a setting include the clean pilot data, the
concentration and width event, a cap on active ideals at every
level, and the numerical scale conditions. No decomposition or
counts for this candidate are assumed. The statement does not
average over signs or pilots.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace SumsetModerate

namespace Setting
variable {s : Setting} {V D : Finset (Finset s.H.carrier)}
    {c : Cell s.H.carrier} {g m b : ℕ}

private theorem center_mass (s : Setting) (c : Cell s.H.carrier) :
    WeightedPoset.mass (moving s.H c.base c.Q₀).weight univ ≤
      WeightedPoset.mass s.H.weight c.Q := by
  have he := congrArg Window.n (full_moving s.H c.base c.Q₀)
  change WeightedPoset.mass (moving s.H c.base c.Q₀).weight univ + 1 =
    WeightedPoset.mass s.H.weight c.Q₀ + 1 at he
  exact (Nat.add_right_cancel he).le.trans (WeightedPoset.mass_mono s.H.weight c.Q₀_subset)

theorem count_high_pool (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hd : D ⊆ c.central) (hsub : D ⊆ V)
    (hl : ∀ I ∈ D, g < 8*activeMass (moving s.H c.base c.Q₀) (piece c.Q₀ I)) :
    (D.card : ℝ) ≤ 2*s.p.terminal*Bands.chargeFactor 1 (terminalRate s.S.θ)*
      s.cost*((g : ℝ)+WeightedPoset.mass s.H.weight c.Q)*
      (decay (terminalRate s.S.θ) b+poolError s.d) := by
  let Q := moving s.H c.base c.Q₀
  let t := fun I : Finset s.H.carrier => (piece c.Q₀ I).card
  have hτ := terminalRate_pos s.S.θ
  have hc := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) s.p.terminal_nonneg
  have hw := s.cost_pos.le
  have ha := Bands.secondary (P := Q) (X := D) (lev := t) (b := b)
    hv.pos hv.le hτ hc hw (fun I _ => (piece c.Q₀ I).card_le_univ) hl
    (fun _ hX _ _ _ _ he => secondary_cell hv he (hX.trans hsub) (hX.trans hd))
  have hm : (WeightedPoset.mass Q.weight univ : ℝ) ≤ (g : ℝ)+WeightedPoset.mass s.H.weight c.Q :=
    (Nat.cast_le.mpr (s.center_mass c)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hR := add_nonneg (decay_pos (terminalRate s.S.θ) b).le (poolError_nonneg s.d)
  have hf := mul_nonneg (mul_nonneg hc hw) (Bands.chargeFactor_nonneg 1 (terminalRate s.S.θ))
  apply ha.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hf) hR).trans_eq
  ring

/-- Count the entire set of central rows in the cell once, if even
one contributing leaf requires the pooled estimate. -/
theorem count_pool (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hb : PoolBound s c g b) :
    ((V ∩ c.central).card : ℝ) ≤ s.p.pooled*s.cost*
      ((g : ℝ)+WeightedPoset.mass s.H.weight c.Q)*
      (decay (terminalRate s.S.θ) b+poolError s.d) := by
  let test := fun I : Finset s.H.carrier =>
    8*activeMass (moving s.H c.base c.Q₀) (piece c.Q₀ I) ≤ g
  let D := V ∩ c.central
  have h₁ := count_low_pool (D := D.filter test) hv hb
    ((filter_subset _ _).trans inter_subset_right)
    ((filter_subset _ _).trans inter_subset_left) (fun _ hi => (mem_filter.mp hi).2)
  have h₂ := count_high_pool (D := D.filter fun I => ¬test I) hv
    ((filter_subset _ _).trans inter_subset_right)
    ((filter_subset _ _).trans inter_subset_left)
    (fun _ hi => lt_of_not_ge (mem_filter.mp hi).2)
  change (D.card : ℝ) ≤ _
  rw [← filter_card_add_filter_neg_card_eq_card test,Nat.cast_add]
  apply (add_le_add h₁ h₂).trans_eq
  unfold Constants.pooled
  ring

theorem primary_cell (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hV : V ⊆ WeightedPoset.ideals s.H.carrier) :
    (V.card : ℝ) ≤ s.p.primary*s.cost*((g : ℝ)+WeightedPoset.mass s.H.weight c.Q)*
      (decay (terminalRate s.S.θ) b+poolError s.d) := by
  have hR := add_nonneg (decay_pos (terminalRate s.S.θ) b).le (poolError_nonneg s.d)
  apply Cells.primary_bound (a := s.H.weight) V c g s.payAll hv.level
    s.p.terminal_nonneg s.p.pooled_nonneg s.cost_pos.le hR
  · intro p hp
    let D := Cells.atLeaf (if s.payAll p then V else V \ c.central) p
    change D.Nonempty → _
    intro hn
    obtain ⟨h₁,h₂⟩ := primary_piece hv hV hp hn
    refine ⟨h₁,h₂.trans ?_⟩
    have := s.p.terminal_nonneg
    have := s.cost_pos
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (error_le s)) (by positivity)
  exact fun h => count_pool hv (pool_of_small_leaf hv h)

theorem high_count (s : Setting) :
    (s.highRows.card : ℝ) ≤ s.p.primary*s.cost*Bands.chargeFactor s.p.r
      (terminalRate s.S.θ)*s.I.n := by
  have hc := s.p.primary_nonneg
  have hcost := s.cost_pos.le
  have he := Bands.primary (P := s.H) (X := s.highRows)
    s.dpos s.p.rpos s.p.cutoff (terminalRate_pos s.S.θ) hc hcost
    (fun _ hi => (mem_filter.mp hi).2)
    (fun _ hv _ _ _ _ h => primary_cell h (hv.trans (filter_subset _ _)))
  apply he.trans
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mass_lt_length s.fits).le)
    (mul_nonneg (mul_nonneg hc hcost) (Bands.chargeFactor_nonneg _ _))

theorem count (s : Setting) : (s.H.size : ℝ) ≤ s.p.total*s.cost*s.I.n := by
  rw [s.split_rows,Nat.cast_add]
  apply (add_le_add s.low_count s.high_count).trans_eq
  unfold Constants.total
  ring

end Setting

/-- The coefficient depends on the fixed parameters and estimates,
before any pilot radius, mask, interval, signs or candidate. -/
theorem setting_bound (θ : Params) (p : Constants θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Setting, s.S.θ = θ → HEq s.p p →
      (s.H.size : ℝ) ≤ C*s.cost*s.I.n := by
  refine ⟨p.total,p.total_nonneg,?_⟩
  intro s hθ hp
  rw [← s.p.total_eq p hθ hp]
  exact s.count

#print axioms Setting.count_high_pool
#print axioms Setting.count_pool
#print axioms Setting.primary_cell
#print axioms Setting.count
#print axioms setting_bound
end SumsetModerate
