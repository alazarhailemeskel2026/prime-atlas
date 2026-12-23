import SparsePenaltyBase
import WeightedDeletion

/-!
# Comparing chain penalties after deleting ideals

Every rank-preserving projection of a nonempty chain supplies a bound
on the new penalty. In particular, passing to any nonempty closed
subfamily costs at most its number of lost ideals times the coefficient
for omitting a level. The proof uses exactly the atom order and merged
weights of WeightedDeletion.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedDeletion
open scoped Classical

variable {P Q : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
variable {A : Finset ℤ} {s u : ℤ} {a : P → ℕ} {b : Q → ℕ}
variable {θ : ℝ} {C : Finset (Finset P)}

/-- Transport a chain through an injective order-preserving map on its
    members. The carrier stays fixed, including all unused gaps. -/
theorem projection (e : Finset P → Finset Q) (hc : Nested C) (hn : C.Nonempty)
    (hi : ∀ I ∈ C, e I ∈ ideals Q)
    (ho : ∀ I ∈ C, ∀ K ∈ C, I ⊆ K → e I ⊆ e K)
    (hj : Set.InjOn e (C : Set (Finset P)))
    (hr : ∀ I ∈ C, rank u b (e I) = rank s a I) (A : Finset ℤ) (θ : ℝ) :
    penalty A u b θ ≤ (cuts (loc A s a) C : ℝ) +
      θ * ((Fintype.card Q + 1 - C.card : ℕ) : ℝ) := by
  have hc' : Nested (C.image e) := by
    constructor
    · intro I hI
      obtain ⟨K, hk, rfl⟩ := mem_image.mp hI
      exact hi K hk
    · intro I hI J hJ
      obtain ⟨K, hk, rfl⟩ := mem_image.mp hI
      obtain ⟨L, hl, rfl⟩ := mem_image.mp hJ
      exact (hc.2 K hk L hl).imp (ho K hk L hl) (ho L hl K hk)
  have hw : cuts (loc A u b) (C.image e) ≤ cuts (loc A s a) C := by
    refine cuts_le.mpr ?_
    intro I hI J hJ
    obtain ⟨K, hk, rfl⟩ := mem_image.mp hI
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hJ
    unfold loc
    rw [hr K hk, hr L hl]
    exact le_cuts (f := loc A s a) hk hl
  refine (penalty_le A u b θ hc' (hn.image e)).trans ?_
  rw [cost, card_image_of_injOn hj]
  exact add_le_add (Nat.cast_le.mpr hw) le_rfl

theorem singleton_bound (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (θ : ℝ) :
    penalty A s a θ ≤ θ * (Fintype.card P : ℝ) := by
  have hs : Nested ({∅} : Finset (Finset P)) := by
    simp [Nested, Down]
  simpa [cost] using (penalty_le A s a θ hs (singleton_nonempty _))

section Restriction
variable [DecidableEq P] {F : Finset (Finset P)}

omit [PartialOrder P] in
/-- Relabeling a restricted lattice cannot create more atoms than
    there were in its ambient coordinates. -/
theorem atom_le (F : Finset (Finset P)) :
    Fintype.card (Atom F) ≤ Fintype.card P := by
  unfold Atom
  rw [Fintype.card_coe]
  exact card_image_le.trans (varying F).card_le_univ

theorem projection_pick (hr : Reweighted F a s) (hc : Nested C) (hne : C.Nonempty)
    (hf : C ⊆ F) (A : Finset ℤ) (θ : ℝ) :
    penalty A (shifted (coordinates F) a s) (merged (coordinates F) a) θ ≤
      (cuts (loc A s a) C : ℝ) + θ * ((Fintype.card (Atom F) + 1 - C.card : ℕ) : ℝ) := by
  refine projection (pick F) hc hne (fun _ _ => pick_ideal F _) ?_ ?_ ?_ A θ
  · intro I hi K hk hik
    apply (coordinates F).put_subset.mp
    rw [put_pick F (hf hi), put_pick F (hf hk)]
    exact hik
  · intro I hi K hk e
    have h := congrArg (coordinates F).put e
    rwa [put_pick F (hf hi), put_pick F (hf hk)] at h
  · intro I hi
    rw [hr.ranks, put_pick F (hf hi)]

/-- A nonempty surviving sublattice has the same carrier ranks. Its
    penalty increases by at most θ for each removed ideal. -/
theorem penalty_delete (A : Finset ℤ) (hr : Reweighted F a s) (hθ : 0 ≤ θ) :
    penalty A (shifted (coordinates F) a s) (merged (coordinates F) a) θ ≤
      penalty A s a θ + θ * ((ideals P \ F).card : ℝ) := by
  obtain ⟨C, hc, hn, he⟩ := minimizer A s a θ
  have h₁ : C \ F ⊆ ideals P \ F := by
    intro I hi
    exact mem_sdiff.mpr ⟨hc.1 (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
  have h₂ := card_le_card h₁
  have hsplit := card_sdiff_add_card_inter C F
  have h₃ : Fintype.card (Atom F) + 1 - (C ∩ F).card ≤
      (Fintype.card P + 1 - C.card) + (ideals P \ F).card := by
    have := atom_le F
    omega
  have hcst := mul_le_mul_of_nonneg_left
    (show ((Fintype.card (Atom F) + 1 - (C ∩ F).card : ℕ) : ℝ)
      ≤ ((Fintype.card P + 1 - C.card : ℕ) : ℝ) + ((ideals P \ F).card : ℝ) by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr h₃) hθ
  rw [mul_add] at hcst
  rw [he, cost, add_assoc]
  rcases (C ∩ F).eq_empty_or_nonempty with hz | hne
  · refine (singleton_bound _ _ _ _).trans ?_
    have hle : Fintype.card (Atom F) ≤ Fintype.card (Atom F) + 1 - (C ∩ F).card := by
      rw [hz, card_empty]
      omega
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hθ).trans
      (hcst.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  · have hn' : Nested (C ∩ F) :=
      ⟨inter_subset_left.trans hc.1, fun _ hi _ hj =>
        hc.2 _ (mem_inter.mp hi).1 _ (mem_inter.mp hj).1⟩
    have hw : cuts (loc A s a) (C ∩ F) ≤ cuts (loc A s a) C :=
      cuts_le.mpr (fun _ hi _ hk => le_cuts (mem_inter.mp hi).1 (mem_inter.mp hk).1)
    exact (projection_pick hr hn' hne inter_subset_right A θ).trans
      (add_le_add (Nat.cast_le.mpr hw) hcst)

theorem survivor_penalty {Z : Finset ℤ} (A : Finset ℤ) (hs : Survivors a s Z F)
    (hne : F.Nonempty) (hθ : 0 ≤ θ) :
    penalty A (shifted (coordinates F) a s) (merged (coordinates F) a) θ ≤
      penalty A s a θ + θ * ((ideals P \ F).card : ℝ) :=
  penalty_delete A (hs.representation hne) hθ

end Restriction

#print axioms projection
#print axioms penalty_delete
#print axioms survivor_penalty
end SparsePenalty
