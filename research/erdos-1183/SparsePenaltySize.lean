import SparsePenaltySampling
import PilotTransferCapped

/-!
# The unrestricted objective on a finite set of retained ranks

The maximum M(Y) is zero or the size of a fitted weighted ideal
lattice. The universal upper bound 2^|Y| on its width makes the
finite variational API applicable without excluding any candidate.
On a subcarrier the objective depends only on the retained sites.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedDeletion
open PilotTransfer (Signs Profile Candidate signs siteMean siteMass)
open scoped Classical

def unrestricted (A : Finset ℤ) : Test where
  sites := A
  mask := {0}
  cap := (2 : ℝ)^A.card
  price := 0
  multiplier := 0
  cap_nonneg := pow_nonneg zero_le_two _
  price_nonneg := le_rfl
  multiplier_nonneg := le_rfl

def Matches (K : Candidate) (Y : Finset ℤ) : Prop :=
  ∀ I ∈ ideals K.carrier, K.rank I ∈ Y

def sizes (Y : Finset ℤ) : Set ℝ :=
  {v | v = 0 ∨ ∃ K : Candidate, Matches K Y ∧ v = (K.size : ℝ)}

def maximum (Y : Finset ℤ) : ℝ := (unrestricted Y).optimum (Y : Set ℤ)

def expected (p : Profile) (A : Finset ℤ) : ℝ :=
  ∑ Y ∈ A.powerset, siteMass p A Y * maximum Y

variable {P : Type} [PartialOrder P] [Fintype P]
variable {A Y : Finset ℤ} {v : ℝ}

theorem unrestricted_score (A : Finset ℤ) (a : P → ℕ) (s : ℤ) :
    (unrestricted A).score a s = ((ideals P).card : ℝ) := by
  rw [Test.score, show (unrestricted A).multiplier = 0 from rfl, zero_mul, sub_zero]

theorem fitted_size {K : Candidate} (h : Matches K Y) : K.size ≤ 2^Y.card := by
  have ht : Fintype.card K.carrier + 1 ≤ Y.card :=
    sites_lower (s := K.shift) K.positive h
  exact (support_bounds K.weight K.positive).2.2.trans (Nat.pow_le_pow_right (by decide)
    (by omega))

theorem size_iff (h : Y ⊆ A) :
    (unrestricted A).Feasible (Y : Set ℤ) v ↔ v ∈ sizes Y := by
  constructor
  · intro hv
    cases hv with
    | empty => exact .inl rfl
    | @model Q ord fin b u ht =>
      let K : Candidate := { carrier := Q, weight := b, positive := ht.positive, shift := u }
      refine .inr ⟨K, ?_, unrestricted_score A b u⟩
      intro I hi
      have he : rank u b I + 0 ∈ Y := ht.tests I hi _ (mem_singleton_self _)
      simpa only [add_zero] using he
  · rintro (rfl | ⟨K, hK, rfl⟩)
    · exact .empty
    have hw : K.width ≤ 2 ^ A.card :=
      K.width_le_size.trans ((fitted_size hK).trans
        (Nat.pow_le_pow_right (by decide) (card_le_card h)))
    have hv : (unrestricted A).Valid (Y : Set ℤ) K.weight K.shift := by
      refine ⟨K.positive, ?_, fun I hi => h (hK I hi), ?_⟩
      · change (K.width : ℝ) ≤ (2 : ℝ)^A.card
        exact_mod_cast hw
      · intro I hi t ht
        have h₀ : t = 0 := mem_singleton.mp ht
        rw [h₀, add_zero]
        exact hK I hi
    have hm : (unrestricted A).Feasible (Y : Set ℤ)
        ((unrestricted A).score K.weight K.shift) := .model hv
    rwa [unrestricted_score] at hm

theorem maximum_spec (Y : Finset ℤ) : IsGreatest (sizes Y) (maximum Y) :=
  ⟨(size_iff Subset.rfl).mp ((unrestricted Y).attained _),
   fun _ h => (unrestricted Y).le_optimum ((size_iff Subset.rfl).mpr h)⟩

theorem maximum_le {B : ℝ} (h₀ : 0 ≤ B)
    (h : ∀ K : Candidate, Matches K Y → (K.size : ℝ) ≤ B) :
    maximum Y ≤ B := by
  rcases (maximum_spec Y).1 with hz | ⟨K, hK, he⟩
  · exact hz.le.trans h₀
  · exact he.le.trans (h K hK)

theorem size_le_maximum {K : Candidate} (h : Matches K Y) : (K.size : ℝ) ≤ maximum Y :=
  (maximum_spec Y).2 (.inr ⟨K, h, rfl⟩)

theorem maximum_nonneg (Y : Finset ℤ) : 0 ≤ maximum Y :=
  (maximum_spec Y).2 (.inl rfl)

theorem signal_maximum (h : Y ⊆ A) :
    (unrestricted A).signal (signs Y) = maximum Y := by
  have he : {z | signs Y z = true} = (Y : Set ℤ) := by ext z; simp [signs]
  rw [Test.signal, he]
  exact le_antisymm
    ((maximum_spec Y).2 ((size_iff h).mp ((unrestricted A).attained _)))
    ((unrestricted A).le_optimum ((size_iff h).mpr (maximum_spec Y).1))

theorem expected_signal (p : Profile) (h : Y ⊆ A) :
    siteMean p Y (unrestricted A).signal = expected p Y := by
  apply sum_congr rfl
  intro U hu
  rw [signal_maximum ((mem_powerset.mp hu).trans h)]

theorem maximum_cap (A : Finset ℤ) :
    maximum A ≤ (A.card : ℝ) * 2 ^ A.card :=
  (unrestricted A).optimum_cap _

/-- The existing interval maximum is the same objective on the subset
    satisfying the interval's availability predicate. -/
theorem idealMax_eq (l : ℤ) (n : ℕ) (F : ℤ → Prop) [DecidablePred F] :
    (PilotTransfer.idealMax l n F : ℝ) =
      maximum ((PilotTransfer.sites l n).filter F) := by
  have he (K : Candidate) : Matches K ((PilotTransfer.sites l n).filter F) ↔
      K.Admissible l n F := by
    simp only [Matches, Candidate.Admissible, mem_filter, PilotTransfer.mem_sites, and_assoc]
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos (PilotTransfer.idealMax l n F) with hz | hp
    · rw [hz, Nat.cast_zero]
      exact maximum_nonneg _
    · obtain ⟨K, hk, e⟩ := PilotTransfer.idealMax_attained hp
      rw [← e]
      exact size_le_maximum ((he K).mpr hk)
  · exact maximum_le (Nat.cast_nonneg _)
      (fun K hk => Nat.cast_le.mpr ((he K).mp hk).le_idealMax)

theorem maskMax_eq (T : Finset ℤ) (l : ℤ) (n : ℕ) (b : Bool) (w : Signs) :
    (PilotTransfer.maskMax T l n b w : ℝ) =
      maximum ((PilotTransfer.sites l n).filter (PilotTransfer.masked T b w)) :=
  idealMax_eq l n (PilotTransfer.masked T b w)

theorem expected_filter (p : Profile) (A : Finset ℤ) :
    siteMean p A (fun w => maximum (A.filter fun z => w z = true)) = expected p A := by
  apply sum_congr rfl
  intro U hu
  have h : A.filter (fun z => signs U z = true) = U := by
    ext z
    simp only [mem_filter, signs, decide_eq_true_eq]
    exact ⟨And.right, fun hz => ⟨mem_powerset.mp hu hz, hz⟩⟩
  simp only [h]

#print axioms idealMax_eq
#print axioms maskMax_eq
#print axioms expected_filter
#print axioms maximum_spec
#print axioms maximum_le
#print axioms size_le_maximum
#print axioms signal_maximum
#print axioms expected_signal
end SparsePenalty
