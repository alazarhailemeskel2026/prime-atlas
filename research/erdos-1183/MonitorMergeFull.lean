import StageLawArray
import MarkerRealRecords

/-!
# Cumulative bounds for complete words

The marker conclusion bounds the number of late positions. A single
cumulative product bound for each tested word, in each orientation,
then gives its balance certificate. Repeated occurrences of the same
ordered record are all retained in this assertion.
-/

set_option autoImplicit false
open Finset MarkerReal StageLaw
open LocalDeletion.Marker.Data (balance)
open ForcedWord (δ mark)
open MonitorLists (factor)
open scoped Classical
noncomputable section

namespace MonitorMerge

variable {L V : Type} (E : Experiment L)

/-- All full-word monitors that enter the complementary estimates. -/
def FullRows (Z : Program V) (w : History ℕ V) : Prop :=
  ∀ a : E.X, E.c.α*a.val.m/4 ≤ a.val.k ∨ E.exceptional (E.base a) →
    Z.Monitored w a.val.m a.val.x a.val.d (range a.val.k)

def FullCaps (Z : Program V) (w : History ℕ V) (C : ℝ) : Prop :=
  ∀ a : E.X, E.c.α*a.val.m/4 ≤ a.val.k ∨ E.exceptional (E.base a) →
    ∃ (O : Finset ℕ) (A D : ℝ), A ≤ (a.val.k:ℝ)/20 ∧
      D ≤ C * (a.val.m:ℝ)^(0.90:ℝ) ∧
      O.card ≤ 2 * (a.val.m:ℝ)^(0.25:ℝ) ∧
      ∀ b, (∏ j ∈ Z.through a.val.m, ∏ i ∈ range a.val.k \ O,
        factor (1/2) b (Z.read j (a.val.x + i*a.val.d) w)) ≤
          (2:ℝ)^(A + (4 + 8 * (balance a.val.m:ℝ)) * (a.val.m:ℝ)^(0.975:ℝ) + D)

theorem full_rows {J : L → ℕ} {β : ℝ}
    (h : ∀ a : E.X, (∑ z ∈ range a.val.k, mark
      (balance a.val.m < J (E.slow (a.val.x + z*a.val.d)))) ≤ β * (range a.val.k).card)
    (hβ : β ≤ δ) (Z : Program V) (w : History ℕ V)
    (hfirst : ∀ n < E.N, Z.first n = J (E.slow n))
    (hr : ∀ n < E.N, Z.Route w n)
    {l C : ℝ} (hl : l ≤ E.c.lower) (hmargin : ∀ m ≥ E.M, Balance.Margin l C m)
    (hc : FullCaps E Z w C) : FullRows E Z w := by
  intro a ha
  have hv := (E.word_ok a).1
  obtain ⟨O,A,D,hA,hD,hO,hcap⟩ := hc a ha
  refine Z.ordinary_monitor (hmargin _ hv.large)
    ((mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans hv.main.1)
    (fun i hi => hr _ (hv.fits i (mem_range.mp hi))) ?_ hA hD hO hcap
  have hs := h a
  rw [card_range] at hs
  refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _)))
  refine le_of_eq (sum_congr rfl ?_)
  intro i hi
  exact congrArg (fun j => mark (balance a.val.m < j)) (hfirst _ (hv.fits i (mem_range.mp hi)))

/-- The numerical margin alone ensures that the omission mask cannot
cover all positions. -/
theorem omissions_lt {k m o : ℕ} {l C : ℝ}
    (h : Balance.Margin l C m) (hk : l * m ≤ k) (hpos : 0 < k) (hC : 0 ≤ C)
    (ho : (o:ℝ) ≤ 2 * (m:ℝ)^(0.25:ℝ)) : o < k := by
  have ht := h.word k hk 0 0 o (by positivity) (by positivity) ho
  have hterm : 0 ≤ (4 + 8 * (balance m:ℝ)) * (m:ℝ)^(0.975:ℝ) := by positivity
  have hp : (0:ℝ) < k := by exact_mod_cast hpos
  have h' : (o:ℝ) < k := by linarith only [ht,hterm,hp]
  exact_mod_cast h'

#print axioms full_rows
#print axioms omissions_lt
end MonitorMerge