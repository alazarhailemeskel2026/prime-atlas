import SentinelSwapResample

/-!
# Numerical estimates for cyclic separation

These are the weight, incidence, step and deletion estimates used to pass
from the unconditioned mixture probabilities to the conditioned law.
The logarithm in the weight threshold is log of the alphabet size.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelSwap.System
open Real Finset
open scoped Classical

variable {V G E C : Type}

def charge (w : E → ℝ) (a : E) : ℝ := exp (-7 * w a / 8)

def far (L : System V G E) (H : Finset E) (a : E) : Finset E :=
  H.filter fun b => Disjoint (L.supp a) (L.supp b)

def unmarked (L : System V G E) (F : Finset E) (T : Finset V) : Finset E :=
  F.filter fun a => (T ∩ L.supp a).card ≤ 1

theorem unmarked_light (L : System V G E) (F : Finset E) (T : Finset V) :
    L.Light (L.unmarked F T) T := fun _ h => (mem_filter.mp h).2

theorem Light.mono {L : System V G E} {F H : Finset E} {T J : Finset V}
    (h : L.Light F T) (hf : H ⊆ F) (hj : J ⊆ T) : L.Light H J :=
  fun a ha => (card_le_card (inter_subset_inter hj (Subset.rfl))).trans (h a (hf ha))

variable [Fintype V] [Fintype G]

/-- The independent law on each copy is uniform on all words. The conditions
are those of `sentinels:hypotheses`. Symmetry and class separation are
separate, since the local estimates need neither of them. -/
structure Hyp (L : System V G E) (F : Finset E) (w : E → ℝ) (c τ : ℝ) : Prop where
  cpos : 0 < c
  tpos : 0 < τ
  small : τ ≤ 1 / 8
  scale : τ ≤ c / 128
  rare : ∀ a ∈ F, prob (world V G) (L.Present a) ≤ exp (-w a)
  linear : ∀ a ∈ F, c * (L.supp a).card ≤ w a
  large : ∀ a ∈ F, 32 * (1 + log (Fintype.card G : ℝ)) ≤ w a
  load : ∀ i, ∑ a ∈ F.filter (fun a => i ∈ L.supp a), exp (-w a / 16) ≤ τ

variable {L : System V G E} {F : Finset E} {w : E → ℝ} {c τ : ℝ}

namespace Hyp
variable (h : L.Hyp F w c τ)
include h

theorem weight_nonneg (a : E) (ha : a ∈ F) : 0 ≤ w a :=
  (mul_nonneg h.cpos.le (Nat.cast_nonneg _)).trans (h.linear a ha)

theorem incident (D : Finset E) (hd : D ⊆ F) (T : Finset V)
    (ht : ∀ a ∈ D, ∃ i ∈ T, i ∈ L.supp a) :
    ∑ a ∈ D, exp (-w a / 16) ≤ T.card * τ := by
  calc
    _ ≤ ∑ a ∈ D, ∑ i ∈ T, if i ∈ L.supp a then exp (-w a / 16) else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨i, hi, hia⟩ := ht a ha
      have hle := single_le_sum (f := fun j => if j ∈ L.supp a then exp (-w a / 16) else 0)
        (fun j _ => by dsimp only; split <;> positivity) hi
      simpa only [if_pos hia] using hle
    _ = ∑ i ∈ T, ∑ a ∈ D.filter (fun a => i ∈ L.supp a), exp (-w a / 16) := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _i ∈ T, τ := by
      apply sum_le_sum
      intro i _
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hd)
        (fun _ _ _ => (exp_pos _).le)).trans (h.load i)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem far_budget {H : Finset E} (hh : H ⊆ F) (a : E) :
    ∑ b ∈ H \ L.far H a, charge w b ≤ (L.supp a).card * τ := by
  let D := H \ L.far H a
  have hd : D ⊆ F := fun _ hb => hh (mem_sdiff.mp hb).1
  refine le_trans (sum_le_sum ?_) (h.incident D hd (L.supp a) ?_)
  · intro b hb
    exact exp_le_exp.mpr (by linarith [h.weight_nonneg b (hd hb)])
  · intro b hb
    obtain ⟨hbH, hbfar⟩ := mem_sdiff.mp hb
    exact not_disjoint_iff.mp fun he => hbfar (mem_filter.mpr ⟨hbH, he⟩)

theorem step_bound {H : Finset E} (hh : H ⊆ F) : L.StepBound H w := by
  intro i
  have hc := h.cpos
  let A := H.filter fun a => i ∈ L.supp a
  calc
    _ ≤ ∑ a ∈ A, (8 / c) * exp (-w a / 16) := by
      apply sum_le_sum
      intro a ha
      have haF := hh (mem_filter.mp ha).1
      have hle : (L.supp a).card * exp (-(w a / 8)) ≤ 8 / c := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hc]
        linarith [h.linear a haF, add_one_le_exp (w a / 8)]
      rw [show -3 * w a / 16 = -(w a / 8) + -w a / 16 by ring, exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (exp_pos _).le
    _ ≤ (8 / c) * τ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hh)
        (fun _ _ _ => (exp_pos _).le)).trans (h.load i)
    _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_iff₀ hc]; linarith [h.scale]

theorem marked_budget {W : ℝ} (hw : 0 ≤ W) (cl : V → C)
    (hc : L.Crossing F w W cl) (T : Finset V) (ht : Set.InjOn cl T) :
    (2 : ℝ) * (∑ a ∈ F \ L.unmarked F T, charge w a) ≤ T.card * exp (-W / 2) := by
  let D := F \ L.unmarked F T
  have hd : D ⊆ F := sdiff_subset
  have hmark (a) (ha : a ∈ D) : W ≤ w a ∧ ∃ i ∈ T, i ∈ L.supp a := by
    obtain ⟨haf, hn⟩ := mem_sdiff.mp ha
    have hlt : 1 < (T ∩ L.supp a).card :=
      lt_of_not_ge fun he => hn (mem_filter.mpr ⟨haf, he⟩)
    obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.mp hlt
    obtain ⟨hit, his⟩ := mem_inter.mp hi
    obtain ⟨hjt, hjs⟩ := mem_inter.mp hj
    exact ⟨hc a haf i his j hjs (fun he => hne (ht hit hjt he)), i, hit, his⟩
  have hle : (∑ a ∈ D, charge w a) ≤ (T.card * τ) * exp (-W / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (h.incident D hd T fun a ha => (hmark a ha).2) (exp_pos _).le)
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [(hmark a ha).1])
  calc
    _ ≤ 2 * (T.card * τ * exp (-W / 2)) := mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = T.card * exp (-W / 2) * (2 * τ) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [h.small])

variable [Nonempty G]

theorem small_charge (a : E) (ha : a ∈ F) : charge w a ≤ 1 / 2 := by
  have hlog : 0 ≤ log (Fintype.card G : ℝ) :=
    log_nonneg (by exact_mod_cast Fintype.card_pos (α := G))
  unfold charge
  rw [show -7 * w a / 8 = -(7 * w a / 8) by ring, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith [h.large a ha, add_one_le_exp (7 * w a / 8)])

/-- This pays for up to two deletions of all neighbors and one pinned site. -/
theorem cost (a : E) (ha : a ∈ F) (d : ℝ) (hd : d ≤ 4 * ((L.supp a).card * τ)) :
    Fintype.card G * prob (world V G) (L.Present a) * exp d ≤ charge w a := by
  have hcard : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.rare a ha) hcard.le) (exp_pos _).le) ?_
  rw [← exp_log hcard, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  have hsc := mul_le_mul_of_nonneg_left h.scale
    (Nat.cast_nonneg (α := ℝ) (L.supp a).card)
  linarith [h.large a ha, h.linear a ha, h.weight_nonneg a ha]

end Hyp
#print axioms Hyp.step_bound
#print axioms Hyp.marked_budget
#print axioms Hyp.cost
end SentinelSwap.System
end
