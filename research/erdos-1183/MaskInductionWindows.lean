import MaskInductionGrid
import WeightedLevelHull
import PilotTransferConcentration
import PilotTransferWidth

/-!
# Test windows for selected moving ideals

Group any chosen subset of ideals of a moving factor by the binned
rank of the common lower ideal at each contributing level. The hull
from the first level in the group through the last is a shifted
weighted candidate. Its entire rank range lies in the test interval.
No restriction is imposed on the active sets of intermediate levels.

Given the local width cap and the complement of the simultaneous
deviation event at the contributing centers, the chosen count is
bounded by the sum of the fixed-mask conditional means plus the
discounted test lengths. An arbitrary original reference shift and
an upper bound on the number of persistent assignments are allowed.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel
open scoped Classical
noncomputable section

namespace MaskInduction

def fullWindow (H : Candidate) : Window :=
  ⟨H.shift, WeightedPoset.mass H.weight univ + 1⟩

def anchorMass (H : Candidate) (J : Finset H.carrier) :=
  WeightedPoset.mass H.weight (A H.carrier J.card)

def activeMass (H : Candidate) (J : Finset H.carrier) :=
  WeightedPoset.mass H.weight (U H.carrier J.card)

def subcandidate (H : Candidate) (l j : ℕ) : Candidate where
  carrier := ↥(V H.carrier l j)
  weight := fun x => H.weight x.val
  positive := fun x => H.positive x.val
  shift := H.rank (A H.carrier l)

variable {H : Candidate} {l j : ℕ} {J : Finset H.carrier}

/-- Transport every hull ideal, preserving its shifted rank. -/
theorem subcandidate_lift (hl : l ≤ j) (hj : j ≤ Fintype.card H.carrier)
    (K : Finset (subcandidate H l j).carrier)
    (hk : K ∈ WeightedPoset.ideals (subcandidate H l j).carrier) :
    ∃ L ∈ hull H.carrier l j, (subcandidate H l j).rank K = H.rank L := by
  refine ⟨paste (A H.carrier l) (W := V H.carrier l j) K, ?_, ?_⟩
  · exact paste_mem_interval A_ideal B_ideal (A_subset_B_of_le hl hj) V_gap hk
  exact (paste_rank V_gap K H.weight H.shift).symm

theorem rank_lt_full (H : Candidate) (J : Finset H.carrier) :
    WeightedPoset.mass H.weight J < (fullWindow H).n :=
  Nat.lt_succ_of_le (WeightedPoset.mass_mono _ (subset_univ J))

namespace Grid
variable {G : Grid} {D : Finset (Finset H.carrier)} {a : ℤ}

def bucket (G : Grid) (H : Candidate) (J : Finset H.carrier) :=
  G.key (anchorMass H J)

def slots (G : Grid) (H : Candidate) (D : Finset (Finset H.carrier)) :=
  D.image (G.bucket H)

theorem uses (hg : G.base = fullWindow H) (D : Finset (Finset H.carrier)) :
    G.used (G.slots H D) := by
  intro j hj
  obtain ⟨J,_,rfl⟩ := mem_image.mp hj
  exact ⟨anchorMass H J, by rw [hg]; exact rank_lt_full H _, rfl⟩

/-- Every ideal on the original level and both endpoint ranks fit.
    The anchor may coincide for distinct levels. -/
theorem endpoint_mem (hg : G.base = fullWindow H)
    (hm : activeMass H J ≤ G.step) :
    H.rank (A H.carrier J.card) ∈ (G.test (G.bucket H J)).points ∧
    H.rank (B H.carrier J.card) ∈ (G.test (G.bucket H J)).points := by
  have he : WeightedPoset.mass H.weight (B H.carrier J.card) =
      anchorMass H J + activeMass H J := by
    have h := rank_gap H.weight 0 U_gap (A_subset_B J.card_le_univ)
    unfold WeightedPoset.rank at h
    unfold anchorMass activeMass
    omega
  have lo := G.range_mem (z := anchorMass H J) (y := anchorMass H J)
    (by rw [hg]; exact rank_lt_full H _) le_rfl (Nat.le_add_right _ _)
  have hi := G.range_mem (z := anchorMass H J) (y := WeightedPoset.mass H.weight
      (B H.carrier J.card)) (by rw [hg]; exact rank_lt_full H _)
    (by rw [he]; exact Nat.le_add_right _ _) (by rw [he]; omega)
  rw [hg] at lo hi
  exact ⟨lo, hi⟩

theorem rank_mem (hg : G.base = fullWindow H) (hj : J ∈ WeightedPoset.ideals H.carrier)
    (hm : activeMass H J ≤ G.step) :
    H.rank J ∈ (G.test (G.bucket H J)).points := by
  obtain ⟨hl, hu⟩ := endpoint_mem hg hm
  obtain ⟨h₁,h₂,_⟩ := active_rank H.weight H.shift
    (mem_level.mpr ⟨hj, rfl⟩ : J ∈ level H.carrier J.card)
  exact Window.mem_points.mpr
    ⟨(Window.mem_points.mp hl).1.trans h₁, h₂.trans_lt (Window.mem_points.mp hu).2⟩

/-- The lower and upper endpoints suffice to fit a full hull. -/
theorem slot_candidate (hg : G.base = fullWindow H)
    (hd : D ⊆ WeightedPoset.ideals H.carrier)
    (hm : ∀ J ∈ D, activeMass H J ≤ G.step)
    {available : ℤ → Prop} (ha : ∀ J ∈ WeightedPoset.ideals H.carrier, available (H.rank J))
    (hj : j ∈ G.slots H D) :
    ∃ C : Candidate, C.Admissible (G.test j).l (G.test j).n available ∧
      (D.filter (fun K => G.bucket H K = j)).card ≤ C.size := by
  let T := D.filter fun K => G.bucket H K = j
  have ht : T.Nonempty := by
    obtain ⟨K,hk,he⟩ := mem_image.mp hj
    exact ⟨K, mem_filter.mpr ⟨hk,he⟩⟩
  obtain ⟨X, hx, hmin⟩ := T.exists_min_image Finset.card ht
  obtain ⟨Y, hy, hmax⟩ := T.exists_max_image Finset.card ht
  have hxy := hmin Y hy
  have hsub : T ⊆ hull H.carrier X.card Y.card := by
    intro K hk
    exact band_hull Y.card_le_univ
      (mem_band.mpr ⟨hd (mem_filter.mp hk).1,hmin K hk,hmax K hk⟩)
  refine ⟨subcandidate H X.card Y.card, ?_, (card_le_card hsub).trans
    (hull_card hxy Y.card_le_univ).le⟩
  intro K hk
  obtain ⟨L,hl,he⟩ := subcandidate_lift (H := H) hxy Y.card_le_univ K hk
  obtain ⟨hi,hleft,hright⟩ := mem_hull.mp hl
  rw [he]
  have hlo := (endpoint_mem hg (hm X (mem_filter.mp hx).1)).1
  have hhi := (endpoint_mem hg (hm Y (mem_filter.mp hy).1)).2
  rw [(mem_filter.mp hx).2] at hlo
  rw [(mem_filter.mp hy).2] at hhi
  refine ⟨(Window.mem_points.mp hlo).1.trans ?_,
    lt_of_le_of_lt ?_ (Window.mem_points.mp hhi).2, ha L hi⟩
  · exact add_le_add le_rfl (Int.ofNat_le.mpr (WeightedPoset.mass_mono _ hleft))
  · exact add_le_add le_rfl (Int.ofNat_le.mpr (WeightedPoset.mass_mono _ hright))

end Grid

/-- A local width estimate at the original reference and absence of
    a simultaneous deviation. Both are independent of the selected
    moving candidate and the particular added support. -/
structure GoodSite (P : Profile) (T : Finset ℤ) (b : Bool) (w : Signs)
    (a u : ℤ) (L : ℕ) : Prop where
  positive : 1 ≤ L
  narrow : (maskWidth {a} (u - 2 * ((L^2 : ℕ) : ℤ)) (4*L^2+1) b w : ℝ) ≤
    (L:ℝ) ^ (0.001 : ℝ)
  clean : ∀ hl : 1 ≤ (L : ℝ), ¬ PilotTransfer.exceptional P T u b hl w

variable {P : Profile} {T U₀ : Finset ℤ} {b : Bool} {w : Signs} {a u : ℤ} {L : ℕ}
    {I : Window} {C : Candidate} {G : Grid} {D : Finset (Finset H.carrier)}

structure Added (U₀ : Finset ℤ) (L : ℕ) : Prop where
  zero : 0 ∈ U₀
  span : ∀ x ∈ U₀, 0 ≤ x ∧ x ≤ ((L^2 : ℕ) : ℤ)
  small : (U₀.card : ℝ) ≤ (L : ℝ) ^ (0.0005 : ℝ)

/-- A single simultaneous test controls a candidate admissible for
    an enlarged mask. Width is witnessed at the original reference. -/
theorem GoodSite.control (h : GoodSite P T b w a u L) (ha : a ∈ T) (hd : Added U₀ L)
    (hl : (L:ℝ) ^ (0.09 : ℝ) ≤ I.n) (hu : I.n ≤ L^2)
    (hne : ∃ z ∈ I.points, |z-u| ≤ ((L^2 : ℕ) : ℤ))
    (hc : C.Admissible I.l I.n (masked (maskSum T U₀) b w)) :
    (C.size : ℝ) ≤ I.mean P (maskSum T U₀) b + I.n * (L : ℝ)^(-0.01 : ℝ) := by
  obtain ⟨z,hz,hdist⟩ := hne
  have hpos : 1 ≤ (L:ℝ) := by exact_mod_cast h.positive
  have hpow : ((L^2 : ℕ) : ℝ) ≤ (L : ℝ)^50 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hpos (by decide)
  have valid : ShiftTest.Valid (L : ℝ) u ⟨U₀,I.l,I.n⟩ := by
    refine ⟨⟨0,hd.zero⟩, ?_, hd.small, hl, (Nat.cast_le.mpr hu).trans hpow, ?_⟩
    · intro x hx
      obtain ⟨hx₀,hx₁⟩ := hd.span x hx
      exact ⟨hx₀, le_trans (by exact_mod_cast hx₁) hpow⟩
    · exact ⟨z,hz,le_trans (by exact_mod_cast hdist) hpow⟩
  have hcap : C.Admissible (u - 2*((L^2 : ℕ) : ℤ)) (4*L^2+1) (masked {a} b w) := by
    intro K hk
    obtain ⟨h₁,h₂,hm⟩ := hc K hk
    rw [abs_le] at hdist
    obtain ⟨h₃,h₄⟩ := Window.mem_points.mp hz
    refine ⟨by omega, by omega, ?_⟩
    intro t ht
    rw [mem_singleton.mp ht]
    exact hm a (left_subset_sum T hd.zero ha)
  exact valid.candidate_bound (h.clean hpos) hc
    ((Nat.cast_le.mpr hcap.le_maskWidth).trans h.narrow)

/-- These are conditions on contributing moving ideals only, apart
    from availability of the full moving factor on its enlarged mask. -/
structure Selected (H : Candidate) (G : Grid) (D : Finset (Finset H.carrier))
    (P : Profile) (T U₀ : Finset ℤ) (b : Bool) (w : Signs) (a : ℤ) (L : ℕ) : Prop where
  base : G.base = fullWindow H
  limit : G.limit = L^2
  pad : G.pad ≤ G.limit
  lower : (L:ℝ) ^ (0.09 : ℝ) ≤ G.length
  reference : a ∈ T
  added : Added U₀ L
  available : ∀ J ∈ WeightedPoset.ideals H.carrier,
    masked (maskSum T U₀) b w (H.rank J)
  ideals : D ⊆ WeightedPoset.ideals H.carrier
  light : ∀ J ∈ D, activeMass H J ≤ G.step
  witness : ∀ J ∈ D, ∃ u : ℤ, GoodSite P T b w a u L ∧
    |H.rank J - u| ≤ ((L^2 : ℕ) : ℤ)

namespace Selected
variable (h : Selected H G D P T U₀ b w a L)
include h

theorem slot (hj : j ∈ G.slots H D) :
    ((D.filter (fun K => G.bucket H K = j)).card : ℝ) ≤
      (G.test j).mean P (maskSum T U₀) b + (G.test j).n * (L:ℝ)^(-0.01 : ℝ) := by
  obtain ⟨C,hc,hn⟩ := Grid.slot_candidate h.base h.ideals h.light h.available hj
  obtain ⟨J,hJ,he⟩ := mem_image.mp hj
  obtain ⟨u,hu,hnear⟩ := h.witness J hJ
  have hz := Grid.rank_mem h.base (h.ideals hJ) (h.light J hJ)
  rw [he] at hz
  exact (Nat.cast_le.mpr hn).trans (hu.control h.reference h.added
    h.lower ((G.length_le h.pad).trans h.limit.le)
    ⟨H.rank J,hz,hnear⟩ hc)

theorem count :
    (D.card : ℝ) ≤ (∑ j ∈ G.slots H D, (G.test j).mean P (maskSum T U₀) b) +
      (L:ℝ)^(-0.01 : ℝ) * ∑ j ∈ G.slots H D, ((G.test j).n : ℝ) := by
  have hm : D.toSet.MapsTo (G.bucket H) (G.slots H D) :=
    fun _ hi => mem_image_of_mem (G.bucket H) hi
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, mul_comm ((L:ℝ)^(-0.01 : ℝ)),
    sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun _ hj => h.slot hj

/-- Multiplication by a persistent assignment count retains the
    discounted error used by the mask induction. -/
theorem price {M N : ℕ} {f : ℝ} (hm : M ≤ N * D.card)
    (hn : (N:ℝ) ≤ (L:ℝ) ^ (0.001 : ℝ)) (hl : 1 ≤ L)
    (hf : (L:ℝ) ^ (-0.001 : ℝ) ≤ f) :
    (M:ℝ) ≤ (N:ℝ) * (∑ j ∈ G.slots H D, (G.test j).mean P (maskSum T U₀) b) +
      f * (L:ℝ)^(-0.008 : ℝ) * ∑ j ∈ G.slots H D, ((G.test j).n : ℝ) := by
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hl
  have he : (N:ℝ) * (L:ℝ)^(-0.01 : ℝ) ≤ f * (L:ℝ)^(-0.008 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hp.le _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hp.le _))
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    norm_num
  refine (show (M:ℝ) ≤ (N:ℝ) * D.card by exact_mod_cast hm).trans ?_
  refine (mul_le_mul_of_nonneg_left h.count (Nat.cast_nonneg N)).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity))

end Selected
#print axioms Grid.slot_candidate
#print axioms GoodSite.control
#print axioms Selected.count
#print axioms Selected.price
end MaskInduction
