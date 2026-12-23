import CarrierCountEnumeration

/-!
# Two remaining sizes in the carrier union bound

The progression is specified by its first two integer sites. Both entries
in an injective sumset are described by references to the carrier. The
product-cardinality condition in the sumset test is used for the
probability of containment. The enumerators can overcount.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset
open scoped Pointwise Classical
noncomputable section

variable {A U : Finset ℤ} {ℓ r d X H : ℕ} {u : ℤ}

def progression (u : ℤ) (d ℓ : ℕ) : Finset ℤ :=
  (range ℓ).image fun j : ℕ => u + (↑(j*d) : ℤ)

theorem progression_card (u : ℤ) (ℓ : ℕ) (hd : 0 < d) :
    (progression u d ℓ).card = ℓ := by
  unfold progression
  rw [card_image_of_injective _ ?_, card_range]
  intro i j h
  have eq : i*d = j*d := by exact_mod_cast add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_right hd eq

def IsProgression (ℓ : ℕ) (U : Finset ℤ) : Prop :=
  ∃ (u : ℤ) (d : ℕ), 0 < d ∧ U = progression u d ℓ

def apFamily (A : Finset ℤ) (ℓ : ℕ) : Finset (Finset ℤ) :=
  A.powerset.filter (IsProgression ℓ)

theorem mem_apFamily : U ∈ apFamily A ℓ ↔ U ⊆ A ∧ IsProgression ℓ U := by
  rw [apFamily,mem_filter,mem_powerset]

theorem apFamily_card (A : Finset ℤ) (hl : 2 ≤ ℓ) :
    (apFamily A ℓ).card ≤ A.card ^ 2 := by
  let f := fun p : ℤ × ℤ => progression p.1 (p.2-p.1).toNat ℓ
  have hs : apFamily A ℓ ⊆ (A ×ˢ A).image f := by
    intro V hV
    obtain ⟨ha,a,k,_,rfl⟩ := mem_apFamily.mp hV
    have h₀ : a ∈ A := ha (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
    have h₁ : a + (k:ℤ) ∈ A := ha (mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩)
    exact mem_image.mpr ⟨(a,a+k),mem_product.mpr ⟨h₀,h₁⟩,by simp [f]⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product,sq]))

/-- A large rectangle whose r² sums are pairwise distinct. -/
def FullPair (r : ℕ) (U : Finset ℤ) : Prop :=
  ∃ (u : ℤ) (E F : Finset ℕ), 0 ∈ E ∧ 0 ∈ F ∧ E.card = r ∧ F.card = r ∧
     (E + F).card = r ^ 2 ∧ U = translate u (E + F)

theorem FullPair.size (h : FullPair r U) : U.card = r ^ 2 := by
  obtain ⟨u,E,F,_,_,_,_,hs,rfl⟩ := h
  exact (translate_card u _).trans hs

def pairFamily (A : Finset ℤ) (r : ℕ) : Finset (Finset ℤ) :=
  A.powerset.filter (FullPair r)

theorem mem_pairFamily : U ∈ pairFamily A r ↔ U ⊆ A ∧ FullPair r U := by
  rw [pairFamily,mem_filter,mem_powerset]

theorem pairFamily_card (A : Finset ℤ) (r : ℕ) :
    (pairFamily A r).card ≤ A.card ^ (4*r+1) := by
  let B := picks (entries A) r
  let C := A.biUnion fun x => (B ×ˢ B).image fun q => translate x (q.1 + q.2)
  have hs : pairFamily A r ⊆ C := by
    intro V hV
    obtain ⟨ha,a,E,F,he,hf,hE,hF,_,rfl⟩ := mem_pairFamily.mp hV
    have hz : 0 ∈ E + F := mem_add.mpr ⟨0,he,0,hf,rfl⟩
    obtain ⟨hu,hb⟩ := contains_entries hz ha
    have he' : E ∈ B :=
      mem_picks ((subset_add_left E hf).trans hb) hE.le (.inr ⟨0,he⟩)
    have hf' : F ∈ B :=
      mem_picks ((subset_add_right F he).trans hb) hF.le (.inr ⟨0,hf⟩)
    exact mem_biUnion.mpr ⟨a,hu,mem_image.mpr ⟨(E,F), mem_product.mpr ⟨he',hf'⟩,rfl⟩⟩
  have hb : B.card ≤ (A.card ^ 2) ^ r :=
    (picks_card _ _).trans (Nat.pow_le_pow_left (entries_card A) r)
  calc
    _ ≤ C.card := card_le_card hs
    _ ≤ A.card * (B ×ˢ B).card := card_biUnion_le_card_mul _ _ _
          (fun _ _ => card_image_le)
    _ ≤ A.card * ((A.card ^ 2) ^ r * (A.card ^ 2) ^ r) := by
      rw [card_product]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb)
    _ = A.card ^ (4*r+1) := by
      rw [pow_succ' A.card (4*r), ← pow_add, ← pow_mul, show 2*(r+r) = 4*r by ring]

/-- Failure of at least one of the three tests. M is the largest allowed
support size in the second test, so this test is strict. -/
def Failure (X H M ℓ r : ℕ) (Y : Finset ℤ) : Prop :=
  (∃ U ⊆ Y, IsProgression ℓ U) ∨
  (∃ U ⊆ Y, M < U.card ∧ ShortSum X H U) ∨
   ∃ U ⊆ Y, FullPair r U

end
end CarrierCount

#print axioms CarrierCount.apFamily_card
#print axioms CarrierCount.pairFamily_card
