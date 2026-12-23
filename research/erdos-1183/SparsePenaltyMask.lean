import SparsePenaltyScores
import Mathlib.Tactic.Linarith

/-!
# Sensitivity of the maximum score

Deleting the ranks affected by one changed site removes at most
2sB³ ideals at width cap B and mask size s. Combining this with the
chain penalty comparison gives a change at most 2sB³(1+λθ) in the
optimal score, including the case in which no candidate survives.
The bound holds for every finite integer carrier.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty.Test
open Finset WeightedPoset WeightedDeletion
open scoped Classical

variable (G : Test)
variable {P : Type} [PartialOrder P] [Fintype P]
variable {X Y : Set ℤ} {s d : ℤ} {a : P → ℕ}

/-- Starts that could test d. -/
def affected (d : ℤ) : Finset ℤ := G.mask.image (fun w => d - w)

def lostBudget : ℝ := (G.mask.card : ℝ) * (2 * G.cap ^ 3)

def oscillation : ℝ := G.lostBudget * (1 + G.multiplier * G.price)

theorem lostBudget_nonneg : 0 ≤ G.lostBudget :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (pow_nonneg G.cap_nonneg _))

theorem budget_le : G.lostBudget ≤ G.oscillation :=
  le_mul_of_one_le_right G.lostBudget_nonneg
    (le_add_of_nonneg_right (mul_nonneg G.multiplier_nonneg G.price_nonneg))

theorem oscillation_nonneg : 0 ≤ G.oscillation := G.lostBudget_nonneg.trans G.budget_le

theorem survivor_valid [DecidableEq P] {F : Finset (Finset P)} (h : G.Valid X a s)
    (hxy : ∀ z, z ≠ d → z ∈ X → z ∈ Y)
    (hf : Survivors a s (G.affected d) F) (hne : F.Nonempty) :
    G.Valid Y (merged (coordinates F) a) (shifted (coordinates F) a s) := by
  have hr := hf.representation hne
  have him (I : Finset (Atom F)) (hi : I ∈ ideals (Atom F)) :
      (coordinates F).put I ∈ F :=
    (show (coordinates F).family ⊆ F from le_of_eq hr.family.symm)
      (mem_image_of_mem (coordinates F).put hi)
  refine ⟨hr.positive, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (hr.widths.le.trans hf.width_le)).trans h.bound
  · intro I hi
    rw [hr.ranks]
    exact h.allowed _ (hf.subset (him I hi))
  · intro I hi w hw
    rw [hr.ranks]
    refine hxy _ ?_ (h.tests _ (hf.subset (him I hi)) _ hw)
    intro he
    exact hf.avoids _ (him I hi) (mem_image.mpr ⟨w, hw, by omega⟩)

theorem score_survives [DecidableEq P] {F : Finset (Finset P)}
    (hf : Survivors a s (G.affected d) F) (hne : F.Nonempty)
    (hl : ((ideals P \ F).card : ℝ) ≤ G.lostBudget) :
    G.score a s ≤ G.score (merged (coordinates F) a) (shifted (coordinates F) a s)
      + G.oscillation := by
  have hr := hf.representation hne
  have hc : ((ideals P).card : ℝ) ≤ (F.card : ℝ) + G.lostBudget := by
    have he := congrArg (fun n : ℕ => (n : ℝ)) (card_sdiff_add_card_eq_card hf.subset)
    simp only [Nat.cast_add] at he
    rw [← he, add_comm]
    exact add_le_add le_rfl hl
  have hcost := (survivor_penalty G.sites hf hne G.price_nonneg).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl G.price_nonneg))
  have hp := mul_le_mul_of_nonneg_left hcost G.multiplier_nonneg
  rw [score, score, hr.sizes, oscillation]
  linarith only [hc, hp]

theorem transfer_model (h : G.Valid X a s) (hxy : ∀ z, z ≠ d → z ∈ X → z ∈ Y) :
    G.score a s ≤ G.optimum Y + G.oscillation := by
  obtain ⟨F, hf, hdel⟩ := delete_ranks a h.positive s (G.affected d) h.bound
  have hz : (G.affected d).card ≤ G.mask.card := card_image_le
  have hl : ((ideals P \ F).card : ℝ) ≤ G.lostBudget :=
    hdel.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz)
      (mul_nonneg zero_le_two (pow_nonneg G.cap_nonneg _)))
  rcases F.eq_empty_or_nonempty with he | hne
  · have hc : ((ideals P).card : ℝ) ≤ G.lostBudget := by simpa [he] using hl
    exact (G.score_le a s).trans ((hc.trans G.budget_le).trans
      (le_add_of_nonneg_left (G.optimum_nonneg Y)))
  · have hv := G.survivor_valid h hxy hf hne
    exact (G.score_survives hf hne hl).trans (add_le_add (G.le_optimum (.model hv)) le_rfl)

theorem transfer (hxy : ∀ z, z ≠ d → z ∈ X → z ∈ Y) :
    G.optimum X ≤ G.optimum Y + G.oscillation := by
  have h := G.attained X
  generalize G.optimum X = v at h ⊢
  cases h with
  | empty => exact add_nonneg (G.optimum_nonneg _) G.oscillation_nonneg
  | model hv => exact G.transfer_model hv hxy

theorem one_site (hxy : ∀ z, z ≠ d → (z ∈ X ↔ z ∈ Y)) :
    |G.optimum X - G.optimum Y| ≤ G.oscillation := by
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_iff_le_add'.mpr (G.transfer (d := d) (fun z h => (hxy z h).mp)),
    sub_le_iff_le_add'.mpr (G.transfer (d := d) (fun z h => (hxy z h).mpr))⟩

#print axioms score_survives
#print axioms transfer
#print axioms one_site
end SparsePenalty.Test
