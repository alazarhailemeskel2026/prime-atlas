import SumsetModerateWindows

/-!
# Counting projected levels over their test windows

The selected moving ideals D may be any subset of the moving
lattice on the enlarged mask. Only their own active weights are
bounded. The finite grid groups them by the rank of the common
lower ideal at each level. Given a mean bound on all test windows,
the assigned count with at most N persistent partners per moving
ideal costs at most six times the padded rank length, times the
per-rank mean bound and discounted concentration error.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace SumsetModerate

variable {T : Finset ℤ} {P : Profile} {a : ℤ} {d : ℕ} {b : Bool}
  {I : Window} {w : Signs} {H Q : Candidate} {G : Grid}
  {D : Finset (Finset Q.carrier)} {M N : ℕ} {f A : ℝ}

structure Projected (P : Profile) (T : Finset ℤ) (b : Bool) (w : Signs)
    (I : Window) (a : ℤ) (d : ℕ) (H Q : Candidate) (G : Grid)
    (D : Finset (Finset Q.carrier)) : Prop where
  event : Simultaneous P T b w I a d
  support : SupportCap H d
  fits : Q.Admissible I.l I.n (masked (maskSum T (supp H)) b w)
  base : G.base = fullWindow Q
  pad : G.pad ≤ G.limit
  lower : (d : ℝ)^(0.09 : ℝ) ≤ G.pad
  upper : G.limit ≤ d^2
  ideals : D ⊆ WeightedPoset.ideals Q.carrier
  light : ∀ J ∈ D, activeMass Q J ≤ G.step

namespace Projected
variable (h : Projected P T b w I a d H Q G D)
include h

theorem near (j : ℕ) : Near (G.test j) I d := by
  have hl : I.l ≤ Q.shift := by
    simpa [Candidate.rank, WeightedPoset.rank, WeightedPoset.mass] using
      (h.fits ∅ WeightedPoset.empty_ideal).1
  have hu := (h.fits univ WeightedPoset.full_ideal).2.1
  unfold Candidate.rank WeightedPoset.rank at hu
  have hd : 0 < d := by have := h.event.scale; omega
  have hp : G.pad ≤ d^42 := (h.pad.trans h.upper).trans
    (Nat.pow_le_pow_right hd (by decide))
  intro x hx
  have hx' := G.test_extended j hx
  rw [h.base] at hx'
  simp only [Window.mem_points, fullWindow] at hx'
  omega

theorem length (j : ℕ) : G.pad ≤ (G.test j).n ∧ (G.test j).n ≤ G.limit :=
  ⟨G.length_ge h.pad (le_max_right _ _), G.length_le h.pad⟩

theorem slot {j : ℕ} (hj : j ∈ G.slots Q D) :
    ((D.filter (fun K => G.bucket Q K = j)).card : ℝ) ≤
      (G.test j).mean P (maskSum T (supp H)) b + (G.test j).n * (d : ℝ)^(-0.01 : ℝ) := by
  obtain ⟨C,hc,hc'⟩ := Grid.slot_candidate h.base h.ideals h.light
    (fun K hk => (h.fits K hk).2.2) hj
  have hlen := h.length j
  exact (Nat.cast_le.mpr hc').trans (h.event.control h.support (h.near j)
    (h.lower.trans (Nat.cast_le.mpr hlen.1)) (hlen.2.trans h.upper) hc)

theorem count (hM : M ≤ N*D.card) (hN : N ≤ H.size)
    (hf : (d : ℝ)^(-0.001 : ℝ) ≤ f) (hA : 0 ≤ A)
    (hm : ∀ J : Window, Near J I d → G.pad ≤ J.n → J.n ≤ G.limit →
      (N : ℝ)*J.mean P (maskSum T (supp H)) b ≤ f*J.n*A) :
    (M : ℝ) ≤ 6*f*(((fullWindow Q).n : ℝ)+G.pad)*(A+(d : ℝ)^(-0.008 : ℝ)) := by
  have hd : 1 ≤ d := le_trans (by decide) h.event.scale
  have hf' : 0 ≤ f := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hf
  have he := error_price hd h.support hN hf
  let B := f*(A+(d : ℝ)^(-0.008 : ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  have hc (j : ℕ) (hj : j ∈ G.slots Q D) :
      (N : ℝ)*((D.filter (fun K => G.bucket Q K = j)).card : ℝ) ≤ B*(G.test j).n := by
    have hlen := h.length j
    have hm' := hm (G.test j) (h.near j) hlen.1 hlen.2
    apply (mul_le_mul_of_nonneg_left (h.slot hj) (Nat.cast_nonneg N)).trans
    unfold B
    linarith only [hm', mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (G.test j).n)]
  have ht := (Grid.uses h.base D).total
  rw [h.base] at ht
  have ht' : (∑ j ∈ G.slots Q D, ((G.test j).n : ℝ)) ≤
      6*(((fullWindow Q).n : ℝ)+G.pad) := by exact_mod_cast ht
  have hmap : D.toSet.MapsTo (G.bucket Q) (G.slots Q D) :=
    fun _ hi => mem_image_of_mem (G.bucket Q) hi
  apply (show (M : ℝ) ≤ (N : ℝ)*D.card by exact_mod_cast hM).trans
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, mul_sum]
  apply (sum_le_sum hc).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ht' hB).trans_eq
  unfold B
  ring

end Projected

#print axioms Projected.near
#print axioms Projected.slot
#print axioms Projected.count
end SumsetModerate
