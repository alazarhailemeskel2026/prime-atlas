import PilotTransferMasks

/-!
# Elementary and enlarged defects on finite pilot laws

Scales are indexed by nonnegative integers j with B = 2^j. A finite
set of such indices is used for the weight. The tests at a given scale
are restricted only by their span fitting the available box. Exact
stationarity allows all translates of each of these tests.

The long length cutoff is εj/2. The short step cutoff is expressed
without a fractional power as 2^j ≤ d^10. Similarly the scale
condition B ≥ L^0.01 is written j ≤ 100i, where L = 2^j and B = 2^i.
Every definition refers to the origin. At a site x use translate x P.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

/-- One color and one available test box. -/
structure DefectSystem where
  ε : ℝ
  A : ℝ
  θ : Params
  R : ℕ
  b : Bool
  ε_pos : 0 < ε
  ε_le : ε ≤ 1

namespace DefectSystem

variable (S : DefectSystem)

abbrev Law (X : Pilot) : Prop := Tests S.ε S.A S.θ S.R S.b X

/-- Below this cutoff the estimates can be absorbed into the constants. -/
def Large (j : ℕ) : Prop := S.θ.c0 ≤ (2 : ℝ) ^ j

/-- Offsets of all integer origins within the given radius. -/
def offsets (r : ℕ) : Finset ℤ := sites (-(r : ℤ)) (2 * r + 1)

theorem mem_offsets {z : ℤ} {r : ℕ} : z ∈ offsets r ↔ -(r : ℤ) ≤ z ∧ z ≤ r := by
  rw [offsets, mem_sites]
  omega

@[simp] theorem offsets_card (r : ℕ) : (offsets r).card = 2 * r + 1 := sites_card _ _

private theorem fits_left {R s : ℕ} : Fits R (-(R : ℤ)) s ↔ s ≤ 2 * R + 1 := by
  unfold Fits
  omega

/-- The factor r is one for elementary defects and two for enlarged ones. -/
def origins (r j : ℕ) : Finset ℤ := offsets (r * 2 ^ (100 * j))

def steps (j : ℕ) : Finset ℕ := range (2 ^ (50 * j) + 1)

theorem mem_steps {d j : ℕ} : d ∈ steps j ↔ d ≤ 2 ^ (50 * j) :=
  mem_range.trans Nat.lt_succ_iff

/-- Both cutoffs on long tests, along with the finite span restriction. -/
def longSet (j d : ℕ) : Finset ℕ :=
  (range (2 * S.R + 2)).filter fun k =>
    Long S.ε S.θ d k ∧ S.ε / 2 * j ≤ k ∧ apSpan d k ≤ 2 * S.R + 1

def shortSet (j d : ℕ) : Finset ℕ :=
  (range (2 * S.R + 2)).filter fun k =>
    Short S.ε S.θ d k ∧ 2 ^ j ≤ d ^ 10 ∧ windowSpan d k ≤ 2 * S.R + 1

variable {S} {j d k r : ℕ} {x : ℤ} {J : Finset ℕ} {P : Profile}

theorem mem_longSet : k ∈ S.longSet j d ↔
    Long S.ε S.θ d k ∧ S.ε / 2 * j ≤ k ∧ apSpan d k ≤ 2 * S.R + 1 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le
    (h.1.bounds S.ε_pos (fits_left.mpr h.2.2)).2)

theorem mem_shortSet : k ∈ S.shortSet j d ↔
    Short S.ε S.θ d k ∧ 2 ^ j ≤ d ^ 10 ∧ windowSpan d k ≤ 2 * S.R + 1 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le (h.1.bounds (fits_left.mpr h.2.2)).2)

theorem shortSet_card (hj : S.Large j) (hd : d ∈ steps j) :
    (S.shortSet j d).card ≤ 52 * 2 ^ j := by
  refine le_trans ?_ (card_range (52 * 2 ^ j)).le
  apply card_le_card
  intro k hk
  have hs := (mem_shortSet.mp hk).1
  have hdp : (0 : ℝ) < d := by exact_mod_cast hs.1
  have h₁ : (d : ℝ) ≤ 2 ^ (50 * j) := by exact_mod_cast mem_steps.mp hd
  have h₂ : Real.logb 2 (2 * d) ≤ ((50 * j + 1 : ℕ) : ℝ) := by
    calc
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (50 * j + 1)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right h₁ (by norm_num)
      _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have h₃ : (j : ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
  have h₄ := hs.2.2
  unfold cutoff at h₄
  have h₅ := (mul_le_mul_of_nonneg_left h₂ S.ε_pos.le).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) S.ε_le)
  unfold Large at hj
  push_cast at h₅
  have hh : (k : ℝ) < 52 * 2 ^ j := by linarith [S.θ.c0_min]
  exact mem_range.mpr (by exact_mod_cast hh)

variable (S)

/-- Failure at one fixed origin and step. -/
def failed (j : ℕ) (x : ℤ) (d : ℕ) (P : Profile) : Prop :=
  (∃ k ∈ S.longSet j d, longFailure S.A S.b d k x P) ∨
  (∃ k ∈ S.shortSet j d, windowFailure S.θ S.b d k x P)

def defect (r j : ℕ) (P : Profile) : Prop :=
  ∃ x ∈ origins r j, ∃ d ∈ steps j, S.failed j x d P

def elementary (j : ℕ) (P : Profile) : Prop := S.defect 1 j P

def enlarged (j : ℕ) (P : Profile) : Prop := S.defect 2 j P

def bad (J : Finset ℕ) (j : ℕ) (P : Profile) : Prop :=
  ∃ y ∈ offsets (2 ^ (10 * j)), ∃ i ∈ J, j ≤ 100 * i ∧ S.enlarged i (translate y P)

/-- The finite weight at the origin. -/
def weight (J : Finset ℕ) (P : Profile) : ℝ :=
  1 + ∑ j ∈ J, if S.bad J j P then (2 : ℝ) ^ (1000 * j) else 0

theorem one_le_weight (J : Finset ℕ) (P : Profile) : 1 ≤ S.weight J P := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem weight_bounded (J : Finset ℕ) : BddAbove (Set.range (S.weight J)) := by
  refine ⟨1 + ∑ j ∈ J, (2 : ℝ) ^ (1000 * j), ?_⟩
  rintro _ ⟨P, rfl⟩
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · positivity

variable {S}

theorem long_defect (hx : x ∈ origins r j) (hd : d ∈ steps j)
    (hk : k ∈ S.longSet j d) (hf : longFailure S.A S.b d k x P) : S.defect r j P :=
  ⟨x, hx, d, hd, Or.inl ⟨k, hk, hf⟩⟩

theorem window_defect (hx : x ∈ origins r j) (hd : d ∈ steps j)
    (hk : k ∈ S.shortSet j d) (hf : windowFailure S.θ S.b d k x P) : S.defect r j P :=
  ⟨x, hx, d, hd, Or.inr ⟨k, hk, hf⟩⟩

theorem elementary_enlarged (h : S.elementary j P) : S.enlarged j P := by
  obtain ⟨z, hz, hf⟩ := h
  obtain ⟨hl, hu⟩ := mem_offsets.mp hz
  exact ⟨z, mem_offsets.mpr ⟨by omega, by omega⟩, hf⟩

theorem bad_of_enlarged (hj : j ∈ J) (h : S.enlarged j P) : S.bad J j P := by
  have he : translate 0 P = P := by funext z; simp [translate]
  have hz := Int.natCast_nonneg (2 ^ (10 * j))
  refine ⟨0, mem_offsets.mpr ⟨neg_nonpos.mpr hz, hz⟩, j, hj, by omega, ?_⟩
  rwa [he]

theorem weight_of_bad (hj : j ∈ J) (h : S.bad J j P) :
    (2 : ℝ) ^ (1000 * j) ≤ S.weight J P := by
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  have hn : ∀ i ∈ J, 0 ≤ if S.bad J i P then (2 : ℝ) ^ (1000 * i) else 0 :=
    fun _ _ => by split <;> positivity
  simpa only [if_pos h] using single_le_sum hn hj

theorem weight_of_enlarged (hj : j ∈ J) (h : S.enlarged j P) :
    (2 : ℝ) ^ (1000 * j) ≤ S.weight J P :=
  weight_of_bad hj (bad_of_enlarged hj h)

end DefectSystem
#print axioms DefectSystem.mem_longSet
#print axioms DefectSystem.mem_shortSet
#print axioms DefectSystem.shortSet_card
#print axioms DefectSystem.weight_bounded
#print axioms DefectSystem.weight_of_enlarged

end PilotTransfer
