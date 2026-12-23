import SumsetModerateResidues
import WeightEqualAP

/-!
# Exact sum of two progressions and the no-gap case

We count one representative per value in the addition table. A pair
(i,j) is discarded precisely when (i-u,j+v) is another valid pair.
The retained pairs have distinct values by coprimality. This proves
the exact rectangle formula even when one length is zero. When u=1
and v is at most the second length, the entire progression between
the two endpoints is present.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightEqual
namespace SumsetModerate

variable {T U : Finset ℤ} {a b : ℤ} {d D g u v k l : ℕ}

theorem run_zprog (hd : 0 < d) (a : ℤ) (k : ℕ) : Run (zprog a d k) k a d := by
  refine ⟨hd, fun i hi => mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩⟩
  simp

theorem run_subset (h : Run T k a d) : zprog a d k ⊆ T := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  simpa only [Int.natCast_mul] using h.2 i (mem_range.mp hi)

private def discarded (k l u v : ℕ) : Finset (ℕ × ℕ) :=
  (range (k-u) ×ˢ range (l-v)).image (fun p => (p.1+u,p.2))

private def reps (k l u v : ℕ) : Finset (ℕ × ℕ) :=
  (range k ×ˢ range l) \ discarded k l u v

private theorem mem_discarded {i j : ℕ} :
    (i,j) ∈ discarded k l u v ↔ i < k ∧ u ≤ i ∧ j+v < l := by
  unfold discarded
  rw [mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, h, he⟩
    simp only [mem_product, mem_range] at h
    simp only [Prod.mk.injEq] at he
    omega
  · rintro ⟨hi, hu, hj⟩
    exact ⟨(i-u,j), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      Prod.ext (Nat.sub_add_cancel hu) rfl⟩

private theorem mem_reps {i j : ℕ} :
    (i,j) ∈ reps k l u v ↔ i < k ∧ j < l ∧ (i < u ∨ l ≤ j+v) := by
  rw [reps, mem_sdiff, mem_product, mem_range, mem_range, mem_discarded]
  omega

private theorem reps_card (k l u v : ℕ) :
    (reps k l u v).card = k*l - (k-u)*(l-v) := by
  have h : discarded k l u v ⊆ range k ×ˢ range l := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi, _, hj⟩ := mem_discarded.mp hij
    exact mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr (by omega)⟩
  have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1+u,p.2)) := by
    rintro ⟨i,j⟩ ⟨x,y⟩ he
    simp only [Prod.mk.injEq, add_left_inj] at he
    exact Prod.ext he.1 he.2
  rw [reps, card_sdiff_of_subset h, discarded, card_image_of_injective _ hinj,
    card_product, card_product, card_range, card_range, card_range, card_range]

private def entry (a b : ℤ) (d D : ℕ) (p : ℕ × ℕ) : ℤ :=
  a + (p.1 : ℤ)*d + b + (p.2 : ℤ)*D

namespace Reduced
variable (r : Reduced d D g u v)
include r

private theorem normalize_pair (a b : ℤ) {i j : ℕ} (hi : i < k) (hj : j < l) :
    ∃ p ∈ reps k l u v, entry a b d D p = entry a b d D (i,j) := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases h : i < u ∨ l ≤ j+v
    · exact ⟨_, mem_reps.mpr ⟨hi, hj, h⟩, rfl⟩
    push_neg at h
    have hpos := r.num
    obtain ⟨p, hp, he⟩ := ih (i-u) (by omega) (by omega) h.2
    refine ⟨p, hp, he.trans ?_⟩
    simp only [entry, Int.natCast_sub h.1, r.step, r.other]
    push_cast
    ring

private theorem ordered_pair {i j p q : ℕ} (hij : (i,j) ∈ reps k l u v)
    (hpq : (p,q) ∈ reps k l u v) (he : entry a b d D (i,j) = entry a b d D (p,q)) :
    i ≤ p := by
  by_contra! hlt
  have hm := r.collision he
  have hp := hm.1.symm.add_le_of_lt hlt
  have hd : (0 : ℤ) < d := by rw [r.step]; exact_mod_cast Nat.mul_pos r.den r.scale
  have hi := mul_lt_mul_of_pos_right (show (p : ℤ) < i by omega) hd
  have hjq : j < q := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show (q : ℤ) ≤ j by omega) (Int.natCast_nonneg D)
    simp only [entry] at he
    omega
  have hq := hm.2.add_le_of_lt hjq
  have := mem_reps.mp hij
  have := mem_reps.mp hpq
  omega

private theorem injective_entries (a b : ℤ) (k l : ℕ) :
    Set.InjOn (entry a b d D) (↑(reps k l u v) : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ hij ⟨p,q⟩ hpq he
  have he₁ := le_antisymm (r.ordered_pair hij hpq he) (r.ordered_pair hpq hij he.symm)
  subst p
  have hd : (D : ℤ) ≠ 0 := by rw [r.other]; exact_mod_cast (Nat.mul_pos r.num r.scale).ne'
  simp only [entry] at he
  exact Prod.ext rfl (Int.ofNat_inj.mp (mul_right_cancel₀ hd (add_left_cancel he)))

/-- The number of distinct sums of the two progressions. -/
theorem rectangle (a b : ℤ) (k l : ℕ) :
    (maskSum (zprog a d k) (zprog b D l)).card = k*l - (k-u)*(l-v) := by
  have he : maskSum (zprog a d k) (zprog b D l) =
      (reps k l u v).image (entry a b d D) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_maskSum.mp hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      obtain ⟨p, hp, he⟩ := r.normalize_pair a b (mem_range.mp hi) (mem_range.mp hj)
      exact mem_image.mpr ⟨p, hp, he.trans (by simp only [entry, Int.natCast_mul, add_assoc])⟩
    · intro hz
      obtain ⟨⟨i,j⟩, hm, rfl⟩ := mem_image.mp hz
      obtain ⟨hi, hj, _⟩ := mem_reps.mp hm
      exact mem_maskSum.mpr ⟨_, mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩,
        _, mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩, by simp only [entry, Int.natCast_mul, add_assoc]⟩
  rw [he, card_image_of_injOn (r.injective_entries a b k l), reps_card]

theorem rectangle_lower (ht : Run T k a d) (hs : Run U l b D) :
    k*l - (k-u)*(l-v) ≤ (maskSum T U).card := by
  rw [← r.rectangle a b k l]
  apply card_le_card
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_maskSum.mp hz
  exact mem_maskSum.mpr ⟨x, run_subset ht hx, y, run_subset hs hy, rfl⟩

end Reduced

/-- Adjacent blocks of l terms overlap or touch. -/
theorem gapless (ht : Run T k a d) (hs : Run U l b D)
    (hk : 0 < k) (hstep : d = v*D) (hv : v ≤ l) :
    Run (maskSum T U) (l + (k-1)*v) (a+b) D := by
  refine ⟨hs.1, ?_⟩
  intro n hn
  have pair : ∃ i < k, ∃ j < l, i*v+j=n := by
    by_cases h : (k-1)*v ≤ n
    · exact ⟨k-1, by omega, n-(k-1)*v, by omega, by omega⟩
    · have hpos : 0 < v := by
        by_contra! hzero
        rw [Nat.eq_zero_of_le_zero hzero, Nat.mul_zero] at h
        omega
      have hi : n/v < k-1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      exact ⟨n/v, by omega, n%v, (Nat.mod_lt _ hpos).trans_le hv,
        by rw [Nat.mul_comm, Nat.div_add_mod]⟩
  obtain ⟨i, hi, j, hj, rfl⟩ := pair
  refine mem_maskSum.mpr ⟨_, ht.2 i hi, _, hs.2 j hj, ?_⟩
  rw [hstep]
  push_cast
  ring

#print axioms Reduced.rectangle
#print axioms Reduced.rectangle_lower
#print axioms gapless
end SumsetModerate
