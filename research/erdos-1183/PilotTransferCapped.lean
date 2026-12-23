import PilotTransferMasks
import WeightedDeletionMask

/-!
# Width-restricted conditional maxima

The capped maximum in the simultaneous mask test is the optimum from
single-rank deletion with zero penalty. Its variational description here
uses precisely the same candidates as the unrestricted maximum. The
one-site bound and the comparison of means apply to arbitrary masks,
including masks tested together on a larger finite sign domain.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

def Candidate.width (C : Candidate) : ℕ :=
  WeightedDeletion.width (WeightedPoset.ideals C.carrier)

theorem Candidate.width_le_size (C : Candidate) : C.width ≤ C.size :=
  WeightedDeletion.width_le.mpr fun _ hs _ => card_le_card hs

/-- No atom penalty is charged in the conditional mask test. -/
def cappedProblem (T : Finset ℤ) (l : ℤ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    WeightedDeletion.Problem where
  ranks := sites l N
  mask := T
  cap := B
  cap_nonneg := hB
  cost := fun _ => 0
  admissible := ⟨fun _ _ => le_rfl, fun _ _ _ _ => (zero_add _).ge⟩
  multiplier := 0
  multiplier_nonneg := le_rfl

def cappedMax (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) {B : ℝ} (hB : 0 ≤ B)
    (w : Signs) : ℝ :=
  (cappedProblem T l N hB).optimum {z | w z = b}

variable {C : Candidate} {T D : Finset ℤ} {l d : ℤ} {N : ℕ} {b : Bool}
  {B M : ℝ} {w v : Signs} {P : Profile}

theorem cappedMax_nonneg (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool)
    (hB : 0 ≤ B) (w : Signs) : 0 ≤ cappedMax T l N b hB w :=
  (cappedProblem T l N hB).optimum_nonneg _

theorem Candidate.Admissible.le_cappedMax (h : C.Admissible l N (masked T b w))
    (hB : 0 ≤ B) (hw : (C.width : ℝ) ≤ B) : (C.size : ℝ) ≤ cappedMax T l N b hB w := by
  have hv : (cappedProblem T l N hB).Valid {z | w z = b} C.weight C.shift :=
    ⟨C.positive, hw, fun I hI =>
      mem_sites.mpr ⟨(h I hI).1, (h I hI).2.1⟩, fun I hI => (h I hI).2.2⟩
  have he := (cappedProblem T l N hB).le_optimum (.model hv)
  simpa only [WeightedDeletion.Problem.score, cappedProblem, zero_mul, sub_zero]
    using he

/-- The supremum description includes the empty choice of value zero. -/
theorem cappedMax_le_iff (hB : 0 ≤ B) (hm : 0 ≤ M) :
    cappedMax T l N b hB w ≤ M ↔
      ∀ C : Candidate, C.Admissible l N (masked T b w) → (C.width : ℝ) ≤ B →
        (C.size : ℝ) ≤ M := by
  refine ⟨fun h _ hc hw => (hc.le_cappedMax hB hw).trans h, ?_⟩
  intro h
  let G := cappedProblem T l N hB
  let Y := {z | w z = b}
  change G.optimum Y ≤ M
  have hv := G.attained Y
  generalize G.optimum Y = m at hv ⊢
  cases hv with
  | empty => exact hm
  | @model A ord fin a s ha =>
    let C : Candidate := { carrier := A, weight := a, positive := ha.positive, shift := s }
    have hc : C.Admissible l N (masked T b w) := by
      intro I hi
      obtain ⟨hl, hu⟩ := mem_sites.mp (ha.allowed I hi)
      exact ⟨hl, hu, ha.tests I hi⟩
    simpa only [WeightedDeletion.Problem.score, G, cappedProblem, zero_mul, sub_zero]
      using h C hc ha.bound

theorem cappedMax_le_maskMax (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool)
    (hB : 0 ≤ B) (w : Signs) : cappedMax T l N b hB w ≤ maskMax T l N b w := by
  apply (cappedMax_le_iff hB (Nat.cast_nonneg _)).mpr
  exact fun _ hc _ => Nat.cast_le.mpr hc.le_idealMax

theorem cappedMax_eq_maskMax (hB : 0 ≤ B)
    (hw : ∀ C : Candidate, C.Admissible l N (masked T b w) → (C.width : ℝ) ≤ B) :
    cappedMax T l N b hB w = maskMax T l N b w := by
  refine le_antisymm (cappedMax_le_maskMax _ _ _ _ _ _) ?_
  rcases Nat.eq_zero_or_pos (maskMax T l N b w) with h | h
  · rw [h, Nat.cast_zero]
    exact cappedMax_nonneg _ _ _ _ _ _
  · obtain ⟨C, hc, he⟩ := idealMax_attained (l := l) (N := N) (A := masked T b w) h
    unfold maskMax
    rw [← he]
    exact hc.le_cappedMax hB (hw C hc)

theorem cappedMax_depends (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (hB : 0 ≤ B) :
    DependsOn (maskSites T l N) (cappedMax T l N b hB) := by
  have mono : ∀ w v : Signs, (∀ z ∈ maskSites T l N, w z = v z) →
      cappedMax T l N b hB w ≤ cappedMax T l N b hB v := by
    intro w v he
    apply (cappedMax_le_iff hB (cappedMax_nonneg _ _ _ _ _ _)).mpr
    intro C hc hw
    refine Candidate.Admissible.le_cappedMax ?_ hB hw
    intro I hi
    obtain ⟨hl, hu, hm⟩ := hc I hi
    exact ⟨hl, hu, fun t ht =>
      (he _ (mem_maskSites (mem_sites.mpr ⟨hl, hu⟩) ht)).symm.trans (hm t ht)⟩
  intro w v he
  exact le_antisymm (mono w v he) (mono v w fun z hz => (he z hz).symm)

/-- A change of one sign affects at most one rank for each shift. -/
theorem cappedMax_one_site (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (hB : 0 ≤ B)
    (he : ∀ z, z ≠ d → w z = v z) :
    |cappedMax T l N b hB w - cappedMax T l N b hB v| ≤ (T.card : ℝ) * (2 * B ^ 3) := by
  apply (cappedProblem T l N hB).one_site (d := d)
  intro z hz
  change w z = b ↔ v z = b
  rw [he z hz]

theorem cappedMean_le_maskMean (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (b : Bool) (hB : 0 ≤ B) (hd : maskSites T l N ⊆ D) :
    siteMean P D (cappedMax T l N b hB) ≤ maskMean P T l N b := by
  rw [← maskMean_enlarge P b hd]
  exact siteMean_mono hP D (cappedMax_le_maskMax T l N b hB)

#print axioms cappedMax_le_iff
#print axioms cappedMax_eq_maskMax
#print axioms cappedMax_one_site
#print axioms cappedMean_le_maskMean

end PilotTransfer
