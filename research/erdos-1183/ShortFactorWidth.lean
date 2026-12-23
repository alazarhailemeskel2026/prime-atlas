import ShortFactorFibers
import ShortFactorProjection

/-!
# Local projection and width bounds

Given the two order restrictions, every ordinary level of a poset
covered by w ≤ T chains has the binomial-ratio bound of the projection
lemma. The number of active points is at most w²(b−1). Applying the
level estimate to those active points gives a uniform explicit bound
for D, and the ideal lattice width is at most D. The final theorem
uses the three tests on the set of available sites.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P] {w T L b : ℕ}

/-- Finite projection lemma, with the denominator cleared.
Only an upper bound on the width of P is needed. -/
theorem projection (h : Bounds P T L b) (hL : 0 < L)
    (hw : w ≤ T) (hw' : AtMost P w) (t : ℕ) :
    let s := min w ((8*T+L-1)/L)
    (U P t).card ≤ w^2 * (b-1) ∧
    (level P t).card * (2*T+s).choose s ≤
      (1+w*(b-1))^s * (2*T+w).choose w := by
  obtain ⟨g⟩ := chain_cover hw'
  refine ⟨active_card g h t, ?_⟩
  have hh : Fintype.card (Fin w) ≤ T := by simpa using hw
  have hc := Rows.count hh hL (Records.full_range g h t)
    (fun S x hx => Records.fibers (g := g) (t := t) (S := S) (x := x) h hx)
  simpa only [Fintype.card_fin,Records.full_card] using hc

/-- Uniform bound on one level, independent of the actual width. -/
theorem level_bound (h : Bounds P T L b) (hL : 0 < L) (t : ℕ) :
    (level P t).card ≤ (1+T*(b-1))^((8*T+L-1)/L) * (3*T).choose T := by
  have hc := (projection h hL le_rfl (h.width hL) t).2
  exact Rows.simplify (L := L) le_rfl (by omega : 0 < 1+T*(b-1))
    (min_le_right _ _) hc

/-- Sum all possible levels, including the empty level. -/
theorem ideal_bound (h : Bounds P T L b) (hL : 0 < L) :
    (ideals P).card ≤ (Fintype.card P + 1) *
      ((1+T*(b-1))^((8*T+L-1)/L) * (3*T).choose T) := by
  have hs : ideals P ⊆ (range (Fintype.card P + 1)).biUnion (level P) := by
    intro I hi
    exact mem_biUnion.mpr ⟨I.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),
      mem_level.mpr ⟨hi,rfl⟩⟩
  have hc := (card_le_card hs).trans
    (card_biUnion_le_card_mul _ _ _ (fun t _ => level_bound h hL t))
  rwa [card_range] at hc

/-- Bound D by using the estimate on the induced active order.
This covers the case of an empty active order as well. -/
theorem active_ideal_bound (h : Bounds P T L b) (hL : 0 < L) :
    D P ≤ (T^2*(b-1)+1) * (1+T*(b-1))^((8*T+L-1)/L) * (3*T).choose T := by
  obtain ⟨t,_,hd⟩ := D_attained P
  have hc : Fintype.card ↥(U P t) ≤ T^2*(b-1) := by
    rw [Fintype.card_coe]
    exact (projection h hL le_rfl (h.width hL) t).1
  rw [← hd,mul_assoc]
  exact (ideal_bound (h.induced (U P t)) hL).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hc _))

/-- Uniform upper bound on D from the absence of the three patterns.
The threshold on X is explicit, with the additional size requirement
that a short factor can have at least two elements. -/
theorem width_bound {X r : ℕ} {Y : Finset ℤ} {s : ℤ}
    {a : P → ℕ} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (ht : (32/η)^5 ≤ (X : ℝ))
    (hr : 0 < r) (hL : 0 < ⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊ - 1)
    (hsafe : ¬ CarrierCount.Failure X ⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊
      ⌊(X : ℝ) ^ (26/25 : ℝ)⌋₊ ⌈η * X / 2⌉₊ r Y)
    (ha : ∀ x, 0 < a x) (hy : (ideals P).image (rank s a) ⊆ Y) :
    let T := ⌊η * X⌋₊
    let L := ⌊(X : ℝ) ^ (1/50 : ℝ)⌋₊ - 1
    let b := r^3
    D P ≤ (T^2*(b-1)+1) * (1+T*(b-1))^((8*T+L-1)/L) * (3*T).choose T :=
  active_ideal_bound (available_bounds hη hη' ht hr hsafe ha hy) hL

#print axioms projection
#print axioms level_bound
#print axioms ideal_bound
#print axioms active_ideal_bound
#print axioms width_bound
end ShortFactor
