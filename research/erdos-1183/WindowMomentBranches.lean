import WindowMomentErase

/-!
# Pointwise payment for a word with collisions

The input is the array of doubled-sign factors for one realization
of the stages. At most one entry per position differs from one.
Omissions are first charged at all stages. The remaining early gain
is handled either by a deterministic cap or by the two alternatives
of the late test. Both right hand products use fixed stage sets and
fixed position sets. The cost of erasing at most two final marks is
four on each branch, regardless of where a position locked.

No assumption is made about independence of any signing decisions.
The early cap and the implication from the trigger to a small gain
on the test stage remain inputs from the balance estimates.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Branch

variable {P J : Type} {T L : Finset J} {U M R : Finset P}
  {f : P → J → ℝ}

/-- Product of a rectangular selection of factors, indexed by stage first. -/
def block (f : P → J → ℝ) (T : Finset J) (U : Finset P) : ℝ :=
  ∏ j ∈ T, ∏ p ∈ U, f p j

/-- The unused stages of any branch are padded by a unit factor. -/
theorem block_pad (hL : L ⊆ T) (U : Finset P) (f : P → J → ℝ) :
    block f L U = ∏ j ∈ T, if j ∈ L then ∏ p ∈ U, f p j else 1 := by
  rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hL]
  rfl

structure Locked (f : P → J → ℝ) (T : Finset J) (U : Finset P) : Prop where
  nonneg : ∀ p ∈ U, ∀ j ∈ T, 0 ≤ f p j
  cap : ∀ p ∈ U, ∀ j ∈ T, f p j ≤ 2
  once : ∀ p ∈ U, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f p i = 1 ∨ f p j = 1

theorem Locked.restrict (h : Locked f T U) (hL : L ⊆ T) (hR : R ⊆ U) :
    Locked f L R :=
  ⟨fun p hp j hj => h.nonneg p (hR hp) j (hL hj),
    fun p hp j hj => h.cap p (hR hp) j (hL hj),
    fun p hp i hi j hj => h.once p (hR hp) i (hL hi) j (hL hj)⟩

theorem Locked.pos (h : Locked f T U) : 0 ≤ block f T U :=
  prod_nonneg fun j hj => prod_nonneg fun p hp => h.nonneg p hp j hj

theorem Locked.omit_sites [DecidableEq P] (h : Locked f T U) (hM : M ⊆ U) :
    block f T U ≤ 2 ^ M.card * block f T (U \ M) :=
  erase_locked U M T f hM h.nonneg (fun p hp => h.cap p (hM hp))
    (fun p hp => h.once p (hM hp))

/-- Some of the two marks may already have been omitted. -/
theorem Locked.drop_marks [DecidableEq P] (h : Locked f T U) (hR : R.card ≤ 2) :
    block f T U ≤ 4 * block f T (U \ R) := by
  let A := R ∩ U
  have hs : A ⊆ U := inter_subset_right
  have ha : A.card ≤ 2 := (card_le_card (show A ⊆ R from inter_subset_left)).trans hR
  have he : U \ A = U \ R := by
    ext p
    by_cases hp : p ∈ U <;> simp [A, hp]
  have hd := erase_two U A T f hs ha h.nonneg (fun p hp => h.cap p (hs hp))
    (fun p hp => h.once p (hs hp))
  rw [he] at hd
  exact hd

/-- Single-cap case for any cut of the stages into early and late. -/
theorem Locked.single [DecidableEq P] [DecidableEq J] (h : Locked f T U) (hM : M ⊆ U) (hL : L ⊆ T)
    (hR : R.card ≤ 2) {c : ℝ} (hc : 0 ≤ c)
    (he : block f (T \ L) (U \ M) ≤ c) :
    block f T U ≤ (2 ^ M.card * c * 4) * block f L ((U \ M) \ R) := by
  have hlate := h.restrict hL (show U \ M ⊆ U from sdiff_subset)
  have hs : block f T (U \ M) =
      block f (T \ L) (U \ M) * block f L (U \ M) := (prod_sdiff hL
        (f := fun i => ∏ p ∈ U \ M, f p i)).symm
  refine (h.omit_sites hM).trans ?_
  rw [hs]
  calc
    _ ≤ 2 ^ M.card * (c * (4 * block f L ((U \ M) \ R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he (hlate.drop_marks hR) hlate.pos hc)
        (by positivity)
    _ = _ := by ring

/-- The trigger is tested on the original outcome, but both branch
products on the right have predetermined masks. The test stage is
removed only in the second branch. -/
theorem Locked.double [DecidableEq P] [DecidableEq J] (h : Locked f T U) (hM : M ⊆ U) (hL : L ⊆ T)
    (hR : R.card ≤ 2) {j : J} (hj : j ∈ L) {g B u v : ℝ}
    (he : block f (T \ L) (U \ M) = (2 : ℝ) ^ g)
    (hcap : g ≤ B + v / 2)
    (htest : B - u < g → (∏ p ∈ U \ M, f p j) ≤ (2 : ℝ) ^ (-v)) :
    block f T U ≤
      (2 ^ M.card * 2 ^ (B - u) * 4) * block f L ((U \ M) \ R) +
      (2 ^ M.card * 2 ^ (B - v / 2) * 4) * block f (L.erase j) ((U \ M) \ R) := by
  have hlate := h.restrict hL (show U \ M ⊆ U from sdiff_subset)
  have hskip := hlate.restrict (erase_subset j L) (Subset.refl _)
  have htr : B - u < g →
      block f L (U \ M) ≤ (2 : ℝ) ^ (-v) * block f (L.erase j) (U \ M) := by
    intro hg
    exact (mul_prod_erase L (fun i => ∏ p ∈ U \ M, f p i) hj).symm.le.trans
      (mul_le_mul_of_nonneg_right (htest hg) hskip.pos)
  have hs : block f T (U \ M) =
      block f (T \ L) (U \ M) * block f L (U \ M) := (prod_sdiff hL
        (f := fun i => ∏ p ∈ U \ M, f p i)).symm
  have halt := alternatives hlate.pos hskip.pos hcap htr
  have hboth := halt.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hlate.drop_marks hR) (by positivity))
    (mul_le_mul_of_nonneg_left (hskip.drop_marks hR) (by positivity)))
  refine (h.omit_sites hM).trans ?_
  rw [hs, he]
  exact (mul_le_mul_of_nonneg_left hboth
    (by positivity : 0 ≤ (2 : ℝ) ^ M.card)).trans_eq (by ring)

#print axioms Locked.omit_sites
#print axioms Locked.drop_marks
#print axioms Locked.single
#print axioms Locked.double

end Branch
end WindowMoment
