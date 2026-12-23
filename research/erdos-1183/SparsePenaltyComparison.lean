import SparsePenaltyIntervals
import SparsePenaltyDeletion

/-!
# Penalty comparison in a carrier interval

Restrict the carrier to the ranks between the endpoints L and R of an
ideal interval. For a nonempty chain in that interval, its projection
to the induced order on the difference Q has exactly the same cut
length as the original chain. This gives the penalty bound with the
new coefficient and with the actual number of missed levels of Q.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]
variable {L R Q : Finset P} {C : Finset (Finset P)}

theorem cuts_carrier (A : Finset ℤ) (s : ℤ) (a : P → ℕ)
    (h : C ⊆ interval L R) :
    cuts (loc (carrier A s a L R) s a) C = cuts (loc A s a) C := by
  have shift (I : Finset P) (hi : I ∈ C) :
      loc A s a L + loc (carrier A s a L R) s a I = loc A s a I := by
    obtain ⟨_, hl, hr⟩ := mem_interval.mp (h hi)
    exact index_window A (rank_mono s a hl) ((rank_mono s a hr).trans (by omega))
  apply le_antisymm
  · refine cuts_le.mpr ?_
    intro I hi K hk
    have h₁ := le_cuts (f := loc A s a) hi hk
    rw [← shift I hi, ← shift K hk] at h₁
    omega
  · refine cuts_le.mpr ?_
    intro I hi K hk
    rw [← shift I hi, ← shift K hk]
    have h₁ := le_cuts (f := loc (carrier A s a L R) s a) hi hk
    omega

/-- The projected chain witnesses the penalty comparison. No cost is
    charged for extra cuts before or after the projected chain. -/
theorem interval_penalty (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (θ : ℝ)
    (hg : IsGap L R Q) (hc : Nested C) (hn : C.Nonempty) (h : C ⊆ interval L R) :
    penalty (carrier A s a L R) (rank s a L) (fun x : Q => a x.val) θ ≤
      (cuts (loc A s a) C : ℝ) + θ * ((Q.card + 1 - C.card : ℕ) : ℝ) := by
  have he (I : Finset P) (hi : I ∈ C) : paste L (piece Q I) = I :=
    paste_piece hg (mem_interval.mp (h hi)).2.1 (mem_interval.mp (h hi)).2.2
  rw [← cuts_carrier A s a h, ← Fintype.card_coe]
  refine projection (piece Q) hc hn ?_ ?_ ?_ ?_ _ θ
  · intro I hi
    exact mem_ideals.mpr (piece_down Q (mem_ideals.mp (hc.1 hi)))
  · intro I _ K _ h₁ x hx
    exact mem_piece.mpr (h₁ (mem_piece.mp hx))
  · intro I hi K hk h₁
    have e := congrArg (paste L) h₁
    rwa [he I hi, he K hk] at e
  · intro I hi
    rw [← paste_rank hg _ a s, he I hi]

/-- Constant upper bound per missed level. -/
theorem interval_penalty_le (A : Finset ℤ) (s : ℤ) (a : P → ℕ)
    {θ T : ℝ} (hθ : 0 ≤ θ) (hT : θ ≤ T) {b : ℕ}
    (hg : IsGap L R Q) (hc : Nested C) (hn : C.Nonempty) (h : C ⊆ interval L R)
    (hb : Q.card + 1 ≤ C.card + b) :
    penalty (carrier A s a L R) (rank s a L) (fun x : Q => a x.val) θ ≤
      (cuts (loc A s a) C : ℝ) + T * (b : ℝ) := by
  refine (interval_penalty A s a θ hg hc hn h).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show Q.card + 1 - C.card ≤ b by omega)) hθ).trans
    (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _))

#print axioms cuts_carrier
#print axioms interval_penalty
#print axioms interval_penalty_le
end SparsePenalty
