import SparsePenaltyFamilies
import SparsePenaltyBlocks
import SparsePenaltyHeavy

/-!
# The finite decomposition for the sparse induction

For a minimizing chain, mark the heavy atoms and split the levels into
blocks of size k. Keep the blocks avoiding all excluded levels, take
the terminal partitions and split their cells into runs. This gives
the exact decomposition before any asymptotic estimates. All bounds
apply to arbitrary finite integer carriers, including negative shifts.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

structure Plan (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (θ δ : ℝ) (k : ℕ) where
  positive : ∀ x, 0 < a x
  fits : Fits A s a
  price : 0 < θ
  threshold : 0 < δ
  block : 0 < k
  chain : Finset (Finset P)
  left : Finset P
  right : Finset P
  ends : Ends chain left right
  minimal : penalty A s a θ = cost A s a θ chain

variable {A : Finset ℤ} {s : ℤ} {a : P → ℕ} {θ δ : ℝ} {k : ℕ}

theorem plan_exists (ha : ∀ x, 0 < a x) (hf : Fits A s a) (hθ : 0 < θ)
    (hδ : 0 < δ) (hk : 0 < k) : Nonempty (Plan A s a θ δ k) := by
  obtain ⟨C, hc, hn, hm⟩ := minimizer A s a θ
  obtain ⟨L, R, he⟩ := ends_exist hc hn
  exact ⟨⟨ha, hf, hθ, hδ, hk, C, L, R, he, hm⟩⟩

namespace Plan

variable (p : Plan A s a θ δ k) {u : Run P}

def toll := charges A s a p.left p.right
def marked := heavy p.left p.right p.toll δ
def banned := excluded p.chain p.marked
def cells := pieces (live P k p.banned)
def runs := family p.chain p.cells
def waste := discarded P k p.banned
def span := cuts (loc A s a) p.chain

theorem span_le : (p.span : ℝ) ≤ penalty A s a θ :=
  (cuts_le_cost A s a p.chain p.price.le).trans p.minimal.ge

theorem banned_le :
    (p.banned.card : ℝ) ≤ penalty A s a θ / θ +
      2 * ((D P : ℝ)^2 * penalty A s a θ / δ + ↑(2 * D P)) :=
  excluded_bound p.ends p.minimal p.price p.threshold

theorem waste_le : p.waste.card ≤ p.banned.card * k * D P :=
  discarded_card P p.block p.banned

theorem waste_real :
    (p.waste.card : ℝ) ≤ (penalty A s a θ / θ +
      2 * ((D P : ℝ)^2 * penalty A s a θ / δ + ↑(2 * D P))) * k * D P := by
  refine (Nat.cast_le.mpr p.waste_le).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.banned_le (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem run_count :
    p.runs.card ≤ (Fintype.card P / k + 1) * (4 * D P ^ 9) :=
  (family_pieces_card p.ends.nested _).trans (Nat.mul_le_mul_right _ (live_card P k p.banned))

theorem run_count_real (hθ : 1 ≤ θ) :
    (p.runs.card : ℝ) ≤ (penalty A s a θ / k + 1) * (4 * (D P : ℝ) ^ 9) := by
  have hk := Nat.cast_pos (α := ℝ) |>.mpr p.block
  have h : ((Fintype.card P / k : ℕ) : ℝ) ≤ penalty A s a θ / k := by
    rw [le_div_iff₀ hk, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (penalty_lower p.positive p.fits hθ)
  refine (Nat.cast_le.mpr p.run_count).trans ?_
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (add_le_add h le_rfl)
    (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))

theorem cell_safe {c : Cell P} (hc : c ∈ p.cells) :
    Disjoint c.levels (excluded p.chain p.marked) := by
  obtain ⟨b, hb, hcb⟩ := piece_inside hc
  apply disjoint_left.mpr
  intro t ht hz
  exact disjoint_left.mp (mem_live.mp hb).2
    (Cell.mem_levels.mpr (hcb.at_parent (Cell.mem_levels.mp ht))) hz

theorem readable : Readable p.chain p.cells :=
  ⟨p.ends.nested, pieces_separated (live_separated P p.block p.banned),
    fun _ hc => piece_terminal hc, fun _ hc => safe_covered (p.cell_safe hc)⟩

theorem traced (hu : u ∈ p.runs) : Run.Traced p.chain u := p.readable.traced hu

theorem light (hu : u ∈ p.runs) : Disjoint u.moving p.marked :=
  Disjoint.mono_left (p.traced hu).moving_sub
    (safe_moving (p.cell_safe (mem_family.mp hu).1))

theorem toll_le (hu : u ∈ p.runs) {x : P} (hx : x ∈ u.moving) : (p.toll x : ℝ) ≤ δ :=
  le_of_not_gt (fun h => disjoint_left.mp (p.light hu) hx (mem_heavy.mpr (.inl h)))

theorem run_span (hu : u ∈ p.runs) : u.cell.span + 1 ≤ k := by
  obtain ⟨b, hb, hcb⟩ := piece_inside (mem_family.mp hu).1
  have h := (p.traced hu).inside.trans hcb
  have h₁ := h.1
  have h₂ := h.2
  have h₃ := live_span p.block hb
  unfold Cell.span at *
  omega

theorem cover {I : Finset P} (hi : I ∈ ideals P) :
    I ∈ p.waste ∨ ∃ u ∈ p.runs, I ∈ band P u.cell.lo u.cell.hi := by
  rcases discard_or_live p.block p.banned hi with h | ⟨b, hb, hbt⟩
  · exact .inl h
  obtain ⟨c, hc, hct⟩ := pieces_cover hb hbt
  obtain ⟨u, hu, hut⟩ := p.readable.cover hc hct
  exact .inr ⟨u, hu, mem_band.mpr ⟨hi, hut⟩⟩

/-- Every retained band is bounded by its product hull. -/
theorem count :
    (ideals P).card ≤ p.waste.card + ∑ u ∈ p.runs, J u.parent.H * J u.moving := by
  let F := fun u : Run P => band P u.cell.lo u.cell.hi
  have h : ideals P ⊆ p.waste ∪ p.runs.biUnion F :=
    fun _ hi => mem_union.mpr ((p.cover hi).imp_right mem_biUnion.mpr)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun _ hu => (p.traced hu).band_count))) _))

end Plan

#print axioms plan_exists
#print axioms Plan.waste_real
#print axioms Plan.run_count_real
#print axioms Plan.traced
#print axioms Plan.light
#print axioms Plan.cover
#print axioms Plan.count
end SparsePenalty
