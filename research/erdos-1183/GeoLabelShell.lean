import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A separated line in a thin spherical shell

Section 13, first part of the norm-label lemma. For an affine sample
indexed by a finite set of positions, assume separation by at least 1/2
in some coordinate of each pair, and oscillation at most 2 of the squared
norms. Seven ordered positions would give squared distances at least 9/4
from the middle position to both extremes. A weighted polarization identity
then contradicts the oscillation bound. This avoids choosing a unit direction
or projecting onto a line, and gives the stronger bound six.
-/

set_option autoImplicit false

namespace GeoLabel

open Finset

noncomputable section

variable {ι : Type} [Fintype ι]

/-- Squared Euclidean norm in finite coordinates. -/
def energy (x : ι → ℝ) : ℝ := ∑ t, (x t)^2

/-- Affinity tested by vanishing of all second divided differences.
The formula makes sense also for repeated indices. -/
def OnLine (J : Finset ℕ) (z : ℕ → ι → ℝ) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, ∀ t,
    ((b : ℝ) - a) * (z c t - z a t) = ((c : ℝ) - a) * (z b t - z a t)

/-- At least one coordinate gives the required separation. -/
def Separated (J : Finset ℕ) (z : ℕ → ι → ℝ) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, a < b → ∃ t, 1/2 ≤ |z b t - z a t|

private theorem small_gap {J : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J) (hd : d ∈ J)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ i ∈ J, ∃ j ∈ J, i < j ∧ 3 * ((j : ℝ) - i) ≤ (d : ℝ) - a := by
  by_cases h : 3 * ((b : ℝ) - a) ≤ (d : ℝ) - a
  · exact ⟨a, ha, b, hb, hab, h⟩
  by_cases h' : 3 * ((c : ℝ) - b) ≤ (d : ℝ) - a
  · exact ⟨b, hb, c, hc, hbc, h'⟩
  exact ⟨c, hc, d, hd, hcd, by linarith only [h, h']⟩

private theorem long_chord {J : Finset ℕ} {z : ℕ → ι → ℝ}
    (hL : OnLine J z) (hS : Separated J z) {a b c d : ℕ}
    (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J) (hd : d ∈ J)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    9/4 ≤ energy (fun t => z d t - z a t) := by
  obtain ⟨i, hi, j, hj, hij, hgap⟩ := small_gap ha hb hc hd hab hbc hcd
  obtain ⟨t, ht⟩ := hS i hi j hj hij
  have hu : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
  have hv : 0 < (d : ℝ) - a :=
    sub_pos.mpr (by exact_mod_cast (hab.trans (hbc.trans hcd)))
  have hx : ((j : ℝ) - i) * (z d t - z a t) =
      ((d : ℝ) - a) * (z j t - z i t) := by
    linear_combination hL a ha j hj d hd t - hL a ha i hi d hd t
  have hy := congrArg abs hx
  rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hv] at hy
  have hcoord : 3/2 ≤ |z d t - z a t| := by
    apply le_of_mul_le_mul_left _ hu
    rw [hy]
    linarith only [hgap, mul_le_mul_of_nonneg_left ht hv.le]
  calc
    (9/4 : ℝ) = (3/2 : ℝ)^2 := by norm_num
    _ ≤ (z d t - z a t)^2 := sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 3/2)])
    _ ≤ energy (fun t => z d t - z a t) :=
      single_le_sum (f := fun u => (z d u - z a u)^2)
        (fun _ _ => sq_nonneg _) (mem_univ t)

/-- For an interior point of a line segment, the weighted linear terms
of the squared norm at the two endpoints cancel. -/
private theorem balance (x y z : ι → ℝ) (p q : ℝ)
    (h : ∀ t, p * (x t - y t) = q * (z t - y t)) :
    p * (energy x - energy y - energy (fun t => y t - x t)) -
      q * (energy z - energy y - energy (fun t => z t - y t)) = 0 := by
  unfold energy
  simp only [← sum_sub_distrib, mul_sum]
  apply sum_eq_zero
  intro t _
  linear_combination 2 * y t * h t

/-- Every separated line in a shell of squared thickness two has at most
six sample positions, hence satisfies the eight-site bound. -/
theorem thin_shell {J : Finset ℕ} {z : ℕ → ι → ℝ}
    (hL : OnLine J z) (hS : Separated J z)
    (hE : ∀ a ∈ J, ∀ b ∈ J, energy (z a) - energy (z b) ≤ 2) :
    J.card ≤ 6 := by
  by_contra h
  have h7 : 7 ≤ J.card := by omega
  let e : Fin 7 ↪o ℕ := J.orderEmbOfCardLe h7
  have hm : ∀ r, e r ∈ J := J.orderEmbOfCardLe_mem h7
  have hs : ∀ {r s : Fin 7}, r < s → e r < e s := fun h => e.strictMono h
  have hleft := long_chord hL hS (hm 0) (hm 1) (hm 2) (hm 3)
    (hs (by decide)) (hs (by decide)) (hs (by decide))
  have hright := long_chord hL hS (hm 3) (hm 4) (hm 5) (hm 6)
    (hs (by decide)) (hs (by decide)) (hs (by decide))
  have hp : 0 < (e 6 : ℝ) - e 3 :=
    sub_pos.mpr (by exact_mod_cast hs (show (3 : Fin 7) < 6 by decide))
  have hq : (e 0 : ℝ) - e 3 < 0 :=
    sub_neg.mpr (by exact_mod_cast hs (show (0 : Fin 7) < 3 by decide))
  have hl : energy (z (e 0)) - energy (z (e 3)) -
      energy (fun t => z (e 3) t - z (e 0) t) < 0 := by
    linarith only [hleft, hE _ (hm 0) _ (hm 3)]
  have hr : energy (z (e 6)) - energy (z (e 3)) -
      energy (fun t => z (e 6) t - z (e 3) t) < 0 := by
    linarith only [hright, hE _ (hm 6) _ (hm 3)]
  have he := balance (z (e 0)) (z (e 3)) (z (e 6))
    ((e 6 : ℝ) - e 3) ((e 0 : ℝ) - e 3) (hL _ (hm 3) _ (hm 6) _ (hm 0))
  exact (sub_neg.mpr ((mul_neg_of_pos_of_neg hp hl).trans
    (mul_pos_of_neg_of_neg hq hr))).ne he

#print axioms thin_shell

end
end GeoLabel
