import PilotTransferDefs
import LinearWord

/-!
# Exact maxima for shifted weighted ideals

The finite maximum over all weighted posets equals the maximum
monochromatic family size of the corresponding rank coloring. The forward
map uses the closed family's own absence-pattern poset. The reverse map
uses an allocation of disjoint integer blocks. All ideals are counted
with their multiplicities even when they have the same rank.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {C : Candidate} {l : ℤ} {N m : ℕ} {A B : ℤ → Prop}

/-- An empty interval cannot fit the bottom ideal, even for an empty poset. -/
theorem Candidate.Admissible.length_pos (h : C.Admissible l N A) : 0 < N := by
  obtain ⟨hl, hu, _⟩ := h ∅ WeightedPoset.empty_ideal
  omega

theorem Candidate.Admissible.atom_bound (h : C.Admissible l N A) :
    Fintype.card C.carrier ≤ N - 1 := by
  apply WeightedPoset.atom_bound C.weight C.positive C.shift l (N - 1)
  intro I hi
  obtain ⟨hl, hu, _⟩ := h I hi
  have hn := h.length_pos
  change l ≤ C.rank I ∧ C.rank I ≤ l + ↑(N - 1)
  omega

theorem Candidate.Admissible.size_le (h : C.Admissible l N A) :
    C.size ≤ 2 ^ (N - 1) := by
  calc
    _ ≤ Fintype.card (Finset C.carrier) := card_le_univ _
    _ = 2 ^ Fintype.card C.carrier := Fintype.card_finset
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h.atom_bound

/-- The enumeration cap in attainable omits no candidate. -/
theorem mem_attainable : m ∈ attainable l N A ↔
    ∃ C : Candidate, C.Admissible l N A ∧ C.size = m := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨C, hc, rfl⟩
  have hb := hc.size_le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le N 1))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb), C, hc, rfl⟩

theorem Candidate.Admissible.le_idealMax (h : C.Admissible l N A) :
    C.size ≤ idealMax l N A :=
  Finset.le_sup (f := id) (mem_attainable.mpr ⟨C, h, rfl⟩)

theorem idealMax_le_iff : idealMax l N A ≤ m ↔
    ∀ C : Candidate, C.Admissible l N A → C.size ≤ m := by
  constructor
  · exact fun h _ hc => hc.le_idealMax.trans h
  · intro h
    apply Finset.sup_le
    intro k hk
    obtain ⟨C, hc, rfl⟩ := mem_attainable.mp hk
    exact h C hc

theorem idealMax_bound (l : ℤ) (N : ℕ) (A : ℤ → Prop) :
    idealMax l N A ≤ 2 ^ (N - 1) :=
  idealMax_le_iff.mpr fun _ hc => hc.size_le

/-- An optimizer may be selected separately for each realized set of ranks. -/
theorem idealMax_attained (h : 0 < idealMax l N A) :
    ∃ C : Candidate, C.Admissible l N A ∧ C.size = idealMax l N A := by
  have hn : (attainable l N A).Nonempty := by
    by_contra he
    simp [idealMax, Finset.not_nonempty_iff_eq_empty.mp he] at h
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup _ hn id
  obtain ⟨C, hc, hsize⟩ := mem_attainable.mp hk
  exact ⟨C, hc, hsize.trans he.symm⟩

theorem idealMax_mono {l' : ℤ} {N' : ℕ} (hl : l' ≤ l) (hu : l + N ≤ l' + N')
    (hAB : ∀ x, l ≤ x → x < l + N → A x → B x) :
    idealMax l N A ≤ idealMax l' N' B := by
  apply idealMax_le_iff.mpr
  intro C h
  apply Candidate.Admissible.le_idealMax
  intro I hi
  obtain ⟨h₁, h₂, ha⟩ := h I hi
  exact ⟨hl.trans h₁, h₂.trans_le hu, hAB _ h₁ h₂ ha⟩

theorem maskMax_antitone {T U : Finset ℤ} (h : T ⊆ U) (l : ℤ) (N : ℕ)
    (b : Bool) (w : ℤ → Bool) : maskMax U l N b w ≤ maskMax T l N b w :=
  idealMax_mono le_rfl le_rfl fun _ _ _ hw t ht => hw t (h ht)

/-- Shift the candidate while leaving all weights and ideals unchanged. -/
def Candidate.move (C : Candidate) (s : ℤ) : Candidate :=
  { C with shift := s + C.shift }

private theorem max_translate_le (l s : ℤ) (N : ℕ) (A : ℤ → Prop) :
    idealMax l N (fun x => A (s + x)) ≤ idealMax (s + l) N A := by
  apply idealMax_le_iff.mpr
  intro C h
  change (C.move s).size ≤ _
  apply Candidate.Admissible.le_idealMax
  intro I hi
  obtain ⟨hl, hu, ha⟩ := h I hi
  have he : (C.move s).rank I = s + C.rank I := by
    simp only [Candidate.rank, Candidate.move, WeightedPoset.rank, add_assoc]
  rw [he]
  exact ⟨by omega, by omega, ha⟩

theorem idealMax_translate (l s : ℤ) (N : ℕ) (A : ℤ → Prop) :
    idealMax l N (fun x => A (s + x)) = idealMax (s + l) N A := by
  refine le_antisymm (max_translate_le l s N A) ?_
  simpa only [neg_add_cancel_left, add_neg_cancel_left] using
    max_translate_le (s + l) (-s) N (fun x => A (s + x))

@[simp] theorem masked_zero (b : Bool) (w : ℤ → Bool) (x : ℤ) :
    masked {0} b w x ↔ w x = b := by simp [masked]

theorem wordMax_eq (b : Bool) (w : Word N) :
    wordMax b w = idealMax 0 N (fun x => read w x = b) := by
  have he : masked {0} b (read w) = (fun x => read w x = b) :=
    funext fun x => propext (masked_zero _ _ _)
  unfold wordMax maskMax
  rw [he]

@[simp] theorem read_nat (w : Word N) (i : ℕ) (hi : i < N) :
    read w i = w ⟨i, hi⟩ := by simp [read, hi]

theorem read_card {n : ℕ} (w : Word (n + 1)) (S : Finset (Fin n)) :
    read w S.card = LinearWord.rankFin w S :=
  read_nat w S.card (Nat.lt_succ_of_le (by simpa using card_le_univ S))

/-- An arbitrary weighted ideal candidate on n+1 integer ranks realizes
a monochromatic sublattice on exactly n coordinates. -/
theorem wordMax_le_M {n : ℕ} (w : Word (n + 1)) (b : Bool) :
    wordMax b w ≤ LinearWord.M (LinearWord.rankFin w) b := by
  rw [wordMax_eq]
  apply idealMax_le_iff.mpr
  intro C hc
  have hfit : ∀ I ∈ WeightedPoset.ideals C.carrier,
      0 ≤ C.rank I ∧ C.rank I ≤ 0 + (n : ℤ) := by
    intro I hi
    obtain ⟨h₁, h₂, _⟩ := hc I hi
    omega
  obtain ⟨B, _, _, hr, hcl, _, hcard, _⟩ :=
    WeightedPoset.realize C.weight C.positive C.shift 0 n hfit
  refine (show C.size = B.family.card from hcard.symm).le.trans ?_
  apply LinearWord.card_le_M
  refine ⟨hcl, ?_⟩
  intro S hS
  obtain ⟨I, hi, rfl⟩ := mem_image.mp hS
  rw [← read_card]
  have hh : ((B.put I).card : ℤ) = C.rank I := by simpa only [add_zero] using hr I
  rw [hh]
  exact (hc I hi).2.2

/-- The converse uses the original family's exact representation. An
absent color is handled before forming the absence-pattern poset. -/
theorem M_le_wordMax {n : ℕ} (w : Word (n + 1)) (b : Bool) :
    LinearWord.M (LinearWord.rankFin w) b ≤ wordMax b w := by
  obtain ⟨F, hF, hsize⟩ := LinearWord.M_attained (LinearWord.rankFin w) b
  rw [← hsize, wordMax_eq]
  rcases F.eq_empty_or_nonempty with he | hn
  · simp [he]
  let B := WeightedPoset.coordinates F
  let C : Candidate := {
    carrier := WeightedPoset.Atom F
    weight := B.weight
    positive := B.positive
    shift := (WeightedPoset.common F).card }
  have hr : F = B.family := WeightedPoset.represent hF.1 hn
  have hs : F.card = C.size := (congrArg Finset.card hr).trans B.family_card
  rw [hs]
  apply Candidate.Admissible.le_idealMax
  intro I hi
  have hm : B.put I ∈ F := hr.ge (mem_image_of_mem B.put hi)
  have he : ((B.put I).card : ℤ) = C.rank I := by
    simpa only [add_zero] using WeightedPoset.coordinate_rank F I
  rw [← he]
  have hh : (B.put I).card ≤ n := by simpa using card_le_univ (B.put I)
  exact ⟨by omega, by omega, (read_card w _).trans (hF.2 _ hm)⟩

/-- Exact equality of the random variables in the two formulations. -/
theorem wordMax_eq_M {n : ℕ} (w : Word (n + 1)) (b : Bool) :
    wordMax b w = LinearWord.M (LinearWord.rankFin w) b :=
  le_antisymm (wordMax_le_M w b) (M_le_wordMax w b)

#print axioms idealMax_attained
#print axioms idealMax_translate
#print axioms wordMax_eq_M

end PilotTransfer
