import LevelProductSupport
import LevelProductCharge

/-!
# A spacing estimate for a translated sum of supports

If the initial mask and persistent support contain m well-spaced sums,
adding any point of the extra free support gives an allowed translated
sum for the final persistent support. Each resulting fiber is controlled
by the width of the extra support and the separation. The only spacing
assumption is on the m selected sums, and the gap may be real.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

def Spaced (X : Finset ℤ) (g : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → g ≤ (y : ℝ) - x

variable {X Y Z : Finset ℤ} {g θ : ℝ} {M : ℕ}

/-- An interval of length b has room for at most 1+b/g selected points. -/
theorem Spaced.interval (hx : Spaced X g) (hg : 0 < g) (hy : Y ⊆ X)
    (L R : ℝ) (hlr : L ≤ R) (h : ∀ y ∈ Y, L ≤ (y : ℝ) ∧ (y : ℝ) ≤ R) :
    (Y.card : ℝ) * g ≤ R - L + g := by
  induction Y using Finset.strongInductionOn generalizing L with
  | _ Y ih =>
    by_cases hn : Y.Nonempty
    · let m := Y.min' hn
      have hm : m ∈ Y := min'_mem Y hn
      have hmL := (h m hm).1
      have htrim (y : ℤ) (he : y ∈ Y.erase m) :
          (m : ℝ) + g ≤ (y : ℝ) ∧ (y : ℝ) ≤ R := by
        obtain ⟨hne,hy'⟩ := mem_erase.mp he
        have hlt : m < y := lt_of_le_of_ne (min'_le _ _ hy') (Ne.symm hne)
        have hs := hx m (hy hm) y (hy hy') hlt
        exact ⟨by linarith,(h y hy').2⟩
      rw [← card_erase_add_one hm,Nat.cast_add,Nat.cast_one]
      by_cases ht : (Y.erase m).Nonempty
      · obtain ⟨z,hz⟩ := ht
        have hcut := (htrim z hz).1.trans (htrim z hz).2
        have hi := ih _ (erase_ssubset hm) ((erase_subset _ _).trans hy) _ hcut htrim
        linarith
      · rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
        linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      linarith

private theorem fiber_bound (hx : Spaced X g) (hg : 0 < g)
    (hy : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ (M : ℤ)) (c z : ℤ) :
    (((X ×ˢ Y).filter (fun p => c+p.1+p.2 = z)).card : ℝ) * g ≤ M + g := by
  let B := X.filter (fun x => z-c-(M : ℤ) ≤ x ∧ x ≤ z-c)
  have hsub : ((X ×ˢ Y).filter (fun p => c+p.1+p.2 = z)).card ≤ B.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hm,he⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hm
      obtain ⟨hl,hr⟩ := hy p.2 h₂
      exact mem_filter.mpr ⟨h₁, by omega, by omega⟩
    · intro p hp q hq he
      have h₁ := (mem_filter.mp hp).2
      have h₂ := (mem_filter.mp hq).2
      exact Prod.ext he (by omega)
  have hb : ∀ x ∈ B, (z:ℝ) - c - M ≤ (x:ℝ) ∧ (x:ℝ) ≤ z - (c:ℝ) := by
    intro x h
    obtain ⟨hl,hr⟩ := (mem_filter.mp h).2
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩
  have hcap := hx.interval hg (filter_subset _ _) _ _ (by linarith [Nat.cast_nonneg (α := ℝ) M]) hb
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) hg.le).trans (by linarith)

/-- Count pairs by their shifted sum. Fixing its first coordinate
then determines its second coordinate, even when Y is not spaced. -/
theorem spaced_pairs (hx : Spaced X g) (hg : 0 < g)
    (hy : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ (M : ℤ)) (c : ℤ)
    (hadd : ∀ x ∈ X, ∀ y ∈ Y, c+x+y ∈ Z) :
    (X.card : ℝ) * Y.card * g ≤ Z.card * (M + g) := by
  let f := fun p : ℤ × ℤ => c+p.1+p.2
  have he : (X ×ˢ Y).card = ∑ z ∈ Z, ((X ×ˢ Y).filter (fun p => f p = z)).card :=
    card_eq_sum_card_fiberwise (f := f) (fun p hp =>
      hadd _ (mem_product.mp hp).1 _ (mem_product.mp hp).2)
  rw [← Nat.cast_mul,← card_product,he,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ _z ∈ Z, ((M : ℝ) + g) := sum_le_sum (fun z _ => fiber_bound hx hg hy c z)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem spaced_estimate (hx : Spaced X g) (hg : 0 < g) (hm : 0 < X.card)
    (hy : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ (M : ℤ)) (c : ℤ)
    (hadd : ∀ x ∈ X, ∀ y ∈ Y, c+x+y ∈ Z)
    (hsmall : (M : ℝ) ≤ θ * g * X.card) :
    (Y.card : ℝ) ≤ (1 / (X.card : ℝ) + θ) * Z.card := by
  have hpos : 0 < (X.card : ℝ) := Nat.cast_pos.mpr hm
  have hmul : 0 < (X.card : ℝ) * g := mul_pos hpos hg
  apply le_of_mul_le_mul_right _ hmul
  calc
    _ = (X.card : ℝ) * Y.card * g := by ring
    _ ≤ (Z.card : ℝ) * (M+g) := spaced_pairs hx hg hy c hadd
    _ ≤ (Z.card : ℝ) * (θ*g*X.card+g) :=
      mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl) (Nat.cast_nonneg _)
    _ = _ := by field_simp; ring

/-- The spacing inequality applies to any convex initial persistent set
inside the final one, independently of the recursion that produced them. -/
theorem spaced_support {P : Type} [PartialOrder P] {W H : Finset P}
    (a : P → ℕ) (ha : ∀ p, 0 < a p) (hv : OrderConvex H) (hh : H ⊆ W)
    {T : Finset ℤ} (hX : X ⊆ sums T (supportZ a H)) (hx : Spaced X g)
    (hg : 0 < g) (hm : 0 < X.card) (hsmall : (mass a (Free W H) : ℝ) ≤ θ * g * X.card) :
    (Free W H).card + 1 ≤ (supportZ a (Free W H)).card ∧
    ((supportZ a (Free W H)).card : ℝ) ≤
      (1 / (X.card : ℝ) + θ) * (sums T (supportZ a W)).card := by
  refine ⟨(supportZ_bounds a ha _).1,?_⟩
  exact spaced_estimate hx hg hm (fun _ hy => supportZ_range hy)
    (mass a (Pre W H)) (fun _ hx' _ hy => mask_translate hv hh (hX hx') hy) hsmall

#print axioms Spaced.interval
#print axioms spaced_pairs
#print axioms spaced_estimate
#print axioms spaced_support

end LevelProduct
