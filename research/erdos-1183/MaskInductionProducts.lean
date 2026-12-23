import MaskInductionWindows
import MaskInductionPacking
import LevelProductProjection

/-!
# Projections of selected ideals to moving factors

Every chosen ideal lies in the given product of two induced orders.
Projection to the moving factor produces a candidate on the full sum
mask. The multiplicity bound can use all persistent assignments, or
any smaller bound proved separately for a restricted collection.

Only the contributing levels must satisfy the local hypotheses.
Their activity and good-site bounds control the projected levels,
including their rank displacement. The test-window bound then applies
to the whole collection at once.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {B R F Q : Finset H.carrier}
    {D : Finset (Finset H.carrier)} {T : Finset ℤ} {I : Window} {P : Profile}
    {G : Grid} {L : ℕ} {a : ℤ} {b : Bool} {w : Signs}

def moving (H : Candidate) (B Q : Finset H.carrier) : Candidate where
  carrier := ↥Q
  weight := fun x => H.weight x.val
  positive := fun x => H.positive x.val
  shift := H.rank B

def projected {H : Candidate} (Q : Finset H.carrier) (D : Finset (Finset H.carrier)) :=
  D.image (piece Q)

theorem projected_mem {K : Finset ↥Q} (hK : K ∈ projected Q D) :
    ∃ J ∈ D, piece Q J = K := mem_image.mp hK

theorem full_moving (H : Candidate) (B Q : Finset H.carrier) :
    fullWindow (moving H B Q) = ⟨H.rank B, WeightedPoset.mass H.weight Q + 1⟩ := by
  have hs : spread (univ : Finset ↥Q) = Q := by
    ext x
    simp [mem_spread]
  have h := spread_mass H.weight (univ : Finset ↥Q)
  rw [hs] at h
  rw [h]
  rfl

/-- A product with a selected collection on possibly sparse levels. -/
structure Chosen (H : Candidate) (B R F Q : Finset H.carrier)
    (D : Finset (Finset H.carrier)) : Prop where
  product : LevelProduct.Factor B R F Q
  subset : D ⊆ interval B R
  nonempty : D.Nonempty
  active : ∀ K ∈ D, F ⊆ U H.carrier K.card

namespace Chosen
variable (h : Chosen H B R F Q D)
include h

theorem ideal {K : Finset H.carrier} (hk : K ∈ D) : K ∈ WeightedPoset.ideals H.carrier :=
  (mem_interval.mp (h.subset hk)).1

theorem part {K : Finset H.carrier} (hk : K ∈ D) (V : Finset H.carrier) :
    K ∩ V ∈ localIdeals V := by
  refine mem_local.mpr ⟨inter_subset_right, ?_⟩
  intro x y hx hy hxy
  exact mem_inter.mpr
    ⟨WeightedPoset.mem_ideals.mp (h.ideal hk) (mem_inter.mp hy).1 hxy, hx⟩

theorem projected_ideals :
    projected Q D ⊆ WeightedPoset.ideals (moving H B Q).carrier := by
  intro J hj
  obtain ⟨K,hk,rfl⟩ := projected_mem (H := H) (Q := Q) hj
  exact WeightedPoset.mem_ideals.mpr (piece_down Q (WeightedPoset.mem_ideals.mp (h.ideal hk)))

theorem count :
    D.card ≤ LevelProduct.J F * (projected Q D).card := by
  have hle : D.card ≤ (WeightedPoset.ideals F ×ˢ projected Q D).card := by
    apply card_le_card_of_injOn (fun K => (piece F K, piece Q K))
    · intro K hk
      exact mem_product.mpr ⟨WeightedPoset.mem_ideals.mpr
        (piece_down F (WeightedPoset.mem_ideals.mp (h.ideal hk))), mem_image_of_mem _ hk⟩
    intro K hk J hj he
    have h₁ : K ∩ F = J ∩ F := by
      simpa only [spread_piece_inter] using congrArg spread (Prod.mk.inj he).1
    have h₂ : K ∩ Q = J ∩ Q := by
      simpa only [spread_piece_inter] using congrArg spread (Prod.mk.inj he).2
    exact (h.product.recover (h.subset hk)).symm.trans
      (by rw [h₁,h₂,h.product.recover (h.subset hj)])
  rw [card_product] at hle
  exact hle

/-- Restricting the assigned ideals can decrease the multiplier, while
    all persistent shifts still enter the availability constraint. -/
theorem available (ha : H.Admissible I.l I.n (masked T b w)) :
    ∀ K ∈ WeightedPoset.ideals (moving H B Q).carrier,
      masked (maskSum T (supportZ H.weight F)) b w ((moving H B Q).rank K) := by
  intro K hk z hz
  have hz' : z ∈ sums T (supportZ H.weight F) := mem_sums.mpr (mem_maskSum.mp hz)
  have hc := h.product.mask (a := H.weight) (s := H.shift) (Y := {v | w v = b})
    (fun J hj t ht => (ha J hj).2.2 t ht) (spread_local hk) hz'
  rw [spread_mass] at hc
  exact hc

theorem active_le {K : Finset H.carrier} (hk : K ∈ D) :
    activeMass (moving H B Q) (piece Q K) ≤ activeMass H K := by
  have hs := h.product.moving_sub (h.part hk F) (h.part hk Q)
  rw [h.product.recover (h.subset hk), ← spread_piece_inter Q K, spread_card] at hs
  have hn := WeightedPoset.mass_mono H.weight hs
  rw [spread_mass] at hn
  exact hn

theorem displacement {K : Finset H.carrier} (hk : K ∈ D) :
    |(moving H B Q).rank (piece Q K) - center H K| ≤ (activeMass H K : ℤ) := by
  have hu := h.active K hk
  have hv := h.product.vary_rank (h.part hk F) (h.part hk Q)
    (by rw [h.product.recover (h.subset hk)]; exact hu) (local_empty F) H.weight H.shift
  rw [h.product.recover (h.subset hk),
    h.product.fill_rank (local_empty F) (h.part hk Q), ← spread_piece_inter Q K, spread_mass] at hv
  have hzero : WeightedPoset.mass H.weight ∅ = 0 := by simp [WeightedPoset.mass]
  rw [hzero, Nat.cast_zero, add_zero] at hv
  change center H K ≤ (moving H B Q).rank (piece Q K) ∧
    (moving H B Q).rank (piece Q K) ≤ center H K + (activeMass H K : ℤ) at hv
  rw [abs_le]
  omega

theorem support_small (hm : ∀ J ∈ D, activeMass H J ≤ L^2/2)
    (hs : ∀ J ∈ D, (LevelProduct.J (U H.carrier J.card) : ℝ) ≤ (L : ℝ)^(0.0005:ℝ)) :
    Added (supportZ H.weight F) L ∧ (LevelProduct.J F : ℝ) ≤ (L:ℝ)^(0.0005:ℝ) := by
  obtain ⟨K,hk⟩ := h.nonempty
  have hc := (Nat.cast_le.mpr (J_mono (h.active K hk))).trans (hs K hk)
  refine ⟨⟨(supportZ_endpoints _ _).1, ?_,
    (Nat.cast_le.mpr (supportZ_bounds H.weight H.positive F).2).trans hc⟩, hc⟩
  intro x hx
  have hu := WeightedPoset.mass_mono H.weight (h.active K hk)
  exact ⟨(supportZ_range hx).1, (supportZ_range hx).2.trans
    (Int.ofNat_le.mpr (hu.trans ((hm _ hk).trans (Nat.div_le_self _ _))))⟩

theorem selected (ha : H.Admissible I.l I.n (masked T b w))
    (hg : G.base = fullWindow (moving H B Q)) (hL : G.limit = L^2)
    (hp : G.pad ≤ G.limit) (hl : (L:ℝ)^(0.09:ℝ) ≤ G.length)
    (ht : a ∈ T) (hm : ∀ J ∈ D, activeMass H J ≤ L^2/2)
    (hs : ∀ J ∈ D, (LevelProduct.J (U H.carrier J.card) : ℝ) ≤ (L : ℝ)^(0.0005:ℝ))
    (hu : ∀ J ∈ D, GoodSite P T b w a (center H J) L) :
    Selected (moving H B Q) G (projected Q D) P T (supportZ H.weight F) b w a L := by
  refine ⟨hg,hL,hp,hl,ht,(h.support_small hm hs).1,h.available ha,
    h.projected_ideals,?_,?_⟩
  · intro J hj
    obtain ⟨K,hk,rfl⟩ := projected_mem (H := H) (Q := Q) hj
    rw [Grid.step,hL]
    exact (h.active_le hk).trans (hm K hk)
  intro J hj
  obtain ⟨K,hk,rfl⟩ := projected_mem (H := H) (Q := Q) hj
  exact ⟨_, hu K hk, (h.displacement hk).trans
    (Int.ofNat_le.mpr ((hm _ hk).trans (Nat.div_le_self _ _)))⟩

end Chosen

/-- The actual windows chosen for a product. -/
def movingGrid (H : Candidate) (B Q : Finset H.carrier) (L r : ℕ)
    (hL : 2 ≤ L^2) : Grid :=
  ⟨fullWindow (moving H B Q), L^2, r, hL, Nat.succ_pos _⟩

def productSlots (G : Grid) (H : Candidate) (B Q : Finset H.carrier)
    (D : Finset (Finset H.carrier)) :=
  G.slots (moving H B Q) (projected Q D)

/-- The geometric and local inputs for the test-window estimate. -/
structure Tested (H : Candidate) (B R F Q : Finset H.carrier) (D : Finset (Finset H.carrier))
    (I : Window) (G : Grid) (L : ℕ) (a : ℤ) (T : Finset ℤ) (P : Profile)
    (b : Bool) (w : Signs) : Prop extends Chosen H B R F Q D where
  admissible : H.Admissible I.l I.n (masked T b w)
  base : G.base = fullWindow (moving H B Q)
  limit : G.limit = L^2
  pad : G.pad ≤ G.limit
  lower : (L:ℝ)^(0.09:ℝ) ≤ G.length
  reference : a ∈ T
  light : ∀ J ∈ D, activeMass H J ≤ L^2/2
  small : ∀ J ∈ D, (LevelProduct.J (U H.carrier J.card) : ℝ) ≤ (L:ℝ)^(0.0005:ℝ)
  good : ∀ J ∈ D, GoodSite P T b w a (center H J) L

namespace Tested
variable (h : Tested H B R F Q D I G L a T P b w)
include h

theorem uses : G.used (productSlots G H B Q D) := Grid.uses h.base _

theorem count_cap {N : ℕ} (hn : N ≤ LevelProduct.J F) :
    (N : ℝ) ≤ (L : ℝ)^(0.001:ℝ) := by
  obtain ⟨K,hk⟩ := h.nonempty
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast (h.good K hk).positive
  exact ((Nat.cast_le.mpr hn).trans (h.toChosen.support_small h.light h.small).2).trans
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))

theorem windows {N : ℕ} {f : ℝ} (hn : N ≤ LevelProduct.J F)
    (hm : D.card ≤ N * (projected Q D).card) (hf : (L:ℝ)^(-0.001:ℝ) ≤ f) :
    (D.card : ℝ) ≤ (N:ℝ) * (∑ j ∈ productSlots G H B Q D,
      (G.test j).mean P (maskSum T (supportZ H.weight F)) b) +
      f * (L:ℝ)^(-0.008:ℝ) * 6 * ((G.base.n : ℝ) + G.pad) := by
  have hs := h.toChosen.selected h.admissible h.base h.limit h.pad h.lower h.reference
    h.light h.small h.good
  obtain ⟨K,hk⟩ := h.nonempty
  have hL := (h.good K hk).positive
  have hp : 0 ≤ f := (Real.rpow_nonneg (Nat.cast_nonneg L) _).trans hf
  have hsum : (∑ j ∈ productSlots G H B Q D, ((G.test j).n:ℝ)) ≤
      6 * ((G.base.n:ℝ)+G.pad) := by exact_mod_cast h.uses.total
  refine (hs.price hm (h.count_cap hn) hL hf).trans ?_
  rw [mul_assoc (f * _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))

theorem cover (hp : G.pad ≤ G.base.n) {C : ℝ} (hc : 6 ≤ C) :
    Cover (productSlots G H B Q D) G.test G.base C := h.uses.cover hp hc

end Tested

#print axioms Chosen.available
#print axioms Chosen.active_le
#print axioms Chosen.displacement
#print axioms Chosen.selected
#print axioms Tested.windows
end MaskInduction
