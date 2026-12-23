import SparsePenaltyEndpoints
import Mathlib.Tactic.Ring

/-!
# New shifts from the persistent factor

For a run, every ideal of the moving factor admits all its former
shifts and the translated rank support of the persistent factor.
The new mask still contains zero, is contained in S+(A-A), and
grows by at least the number of persistent atoms. This compensates
for the multiplicity of the persistent factor whenever 0 ≤ ρ ≤ 1/2.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical

theorem sums_lower {X Y : Finset ℤ} (hx : X.Nonempty) (hy : Y.Nonempty) :
    X.card + Y.card ≤ (sums X Y).card + 1 := by
  let a := X.max' hx
  let b := Y.min' hy
  have ha : a ∈ X := max'_mem _ hx
  have hb : b ∈ Y := min'_mem _ hy
  let U := X.image fun x => x + b
  let V := (Y.erase b).image fun y => a + y
  have hd : Disjoint U V := by
    apply disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨x, hx', rfl⟩ := mem_image.mp h₁
    obtain ⟨y, hy', he⟩ := mem_image.mp h₂
    obtain ⟨hne, hy'⟩ := mem_erase.mp hy'
    have hxa : x ≤ a := le_max' X x hx'
    have hby : b ≤ y := min'_le Y y hy'
    omega
  have hu : U ∪ V ⊆ sums X Y := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨x, hx', rfl⟩ := mem_image.mp h
      exact mem_sums.mpr ⟨x, hx', b, hb, rfl⟩
    · obtain ⟨y, hy', rfl⟩ := mem_image.mp h
      exact mem_sums.mpr ⟨a, ha, y, (mem_erase.mp hy').2, rfl⟩
  have h := card_le_card hu
  rw [card_union_of_disjoint hd] at h
  have he : U.card = X.card := card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  have he' : V.card = (Y.erase b).card := card_image_of_injective _ (fun _ _ e => add_left_cancel e)
  rw [he, he'] at h
  have := card_erase_add_one hb
  omega

def differences (A : Finset ℤ) := (A ×ˢ A).image fun p => p.1 - p.2

theorem differences_card (A : Finset ℤ) : (differences A).card ≤ A.card ^ 2 := by
  rw [sq]
  exact card_image_le.trans (card_product _ _).le

theorem shifted_card (S A : Finset ℤ) :
    (sums S (differences A)).card ≤ S.card * A.card ^ 2 :=
  card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul_left _ (differences_card A)))

namespace Run

variable {P : Type} [PartialOrder P] [Fintype P]
variable {A S : Finset ℤ} {s : ℤ} {a : P → ℕ} {u : Run P}

def mask (u : Run P) (S : Finset ℤ) (a : P → ℕ) : Finset ℤ :=
  (sums S (supportZ a u.parent.H)).image fun z => z - (mass a u.star : ℤ)

theorem mask_card (u : Run P) (S : Finset ℤ) (a : P → ℕ) :
    (u.mask S a).card = (sums S (supportZ a u.parent.H)).card :=
  card_image_of_injective _ (fun _ _ e => by omega)

theorem mask_growth (u : Run P) (hS : S.Nonempty) (ha : ∀ x, 0 < a x) :
    S.card + u.parent.H.card ≤ (u.mask S a).card := by
  rw [mask_card]
  have h := (supportZ_bounds a ha u.parent.H).1
  have hn : (supportZ a u.parent.H).Nonempty := card_pos.mp (by omega)
  have := sums_lower hS hn
  omega

theorem discount (u : Run P) (hS : S.Nonempty) (ha : ∀ x, 0 < a x)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h₂ : 2 * ρ ≤ 1) :
    (J u.parent.H : ℝ) * ρ ^ ((u.mask S a).card - 1) ≤
      ρ ^ (S.card - 1) * (2 * ρ) ^ u.parent.H.card := by
  have hm := u.mask_growth hS ha
  have hs := card_pos.mpr hS
  have he : (S.card - 1) + u.parent.H.card ≤ (u.mask S a).card - 1 := by omega
  have h₁ : ρ ≤ 1 := (show ρ ≤ 2 * ρ by rw [two_mul]; exact le_add_of_nonneg_right hρ).trans h₂
  have hpow := pow_le_pow_of_le_one hρ h₁ he
  have hj : (J u.parent.H : ℝ) ≤ 2 ^ u.parent.H.card := by
    exact_mod_cast J_upper u.parent.H
  refine (mul_le_mul hj hpow (pow_nonneg hρ _) (pow_nonneg (by norm_num) _)).trans ?_
  rw [pow_add, mul_pow]
  exact le_of_eq (by ring)

theorem factor_bound (u : Run P) (hS : S.Nonempty) (ha : ∀ x, 0 < a x)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h₂ : 2 * ρ ≤ 1) :
    (J u.parent.H : ℝ) * ρ ^ ((u.mask S a).card - 1) ≤ ρ ^ (S.card - 1) :=
  (u.discount hS ha hρ h₂).trans (mul_le_of_le_one_right
    (pow_nonneg hρ _) (pow_le_one₀ (mul_nonneg zero_le_two hρ) h₂))

namespace Valid

theorem star_mem (hu : u.Valid) (a : P → ℕ) :
    (mass a u.star : ℤ) ∈ supportZ a u.parent.H :=
  mem_supportZ.mpr ⟨_, hu.local_star, rfl⟩

theorem mask_contains (hu : u.Valid) (a : P → ℕ) (S : Finset ℤ) :
    S ⊆ u.mask S a := by
  intro t ht
  exact mem_image.mpr ⟨t + (mass a u.star : ℤ),
    mem_sums.mpr ⟨t, ht, _, hu.star_mem a, rfl⟩, by omega⟩

theorem mask_subset (hu : u.Valid) (hf : Fits A s a) (S : Finset ℤ) :
    u.mask S a ⊆ sums S (differences A) := by
  let b := rank s a (WeightedLevel.A P u.cell.lo)
  have h (x : ℤ) (hx : x ∈ supportZ a u.parent.H) : b + x ∈ A := by
    obtain ⟨I, hi, he⟩ := mem_image.mp (hu.product.endpoints s hx).1
    exact he ▸ hf _ hi
  intro z hz
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
  obtain ⟨t, ht, x, hx, rfl⟩ := mem_sums.mp hv
  let m : ℤ := mass a u.star
  have hd : x - m ∈ differences A := by
    refine mem_image.mpr ⟨(b+x, b+m), mem_product.mpr ⟨h _ hx, h _ (hu.star_mem a)⟩, ?_⟩
    change b+x-(b+m) = x-m
    omega
  exact mem_sums.mpr ⟨t, ht, _, hd, by unfold m; omega⟩

theorem mask_tests (hu : u.Valid) {Y : Set ℤ}
    (htest : ∀ I ∈ ideals P, ∀ t ∈ S, rank s a I + t ∈ Y) :
    ∀ K ∈ ideals u.moving, ∀ z ∈ u.mask S a,
      rank (rank s a u.lower) (u.weights a) K + z ∈ Y := by
  intro K hK z hz
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
  have h := hu.product.rebase (b := mass a u.star) htest (spread_local hK) hv
  rw [spread_mass] at h
  rw [hu.lower_rank a s]
  exact h

end Valid
end Run

#print axioms sums_lower
#print axioms Run.mask_growth
#print axioms Run.discount
#print axioms Run.factor_bound
#print axioms Run.Valid.mask_subset
#print axioms Run.Valid.mask_tests
end SparsePenalty
