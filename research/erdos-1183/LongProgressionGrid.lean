import MaskInductionSites

/-!
# Testing levels of small active mass

The grid uses the entire ambient interval. This makes every test
independent of the selected candidate and sign sample. The hull
between the first and last contributing levels fits into a single test
whenever their active masses do not exceed its half-length.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel
open scoped Classical
noncomputable section
namespace LongProgression

variable {H : Candidate} {I : Window} {G : Grid} {J : Finset H.carrier}
    {Y : Finset (Finset H.carrier)} {available : ℤ → Prop}

def slots (G : Grid) := (range G.base.n).image G.key

def offset (I : Window) (H : Candidate) (K : Finset H.carrier) :=
  (H.rank K - I.l).toNat

def slot (G : Grid) (H : Candidate) (J : Finset H.carrier) :=
  G.key (offset G.base H (A H.carrier J.card))

theorem used (G : Grid) : G.used (slots G) := by
  intro i hi
  obtain ⟨n,hn,he⟩ := mem_image.mp hi
  exact ⟨n,mem_range.mp hn,he⟩

theorem offset_bound (ha : H.Admissible I.l I.n available)
    (hj : J ∈ WeightedPoset.ideals H.carrier) :
    offset I H J < I.n ∧ I.l + (offset I H J:ℤ) = H.rank J := by
  obtain ⟨hx,hy,_⟩ := ha J hj
  unfold offset
  omega

theorem endpoints (ha : H.Admissible G.base.l G.base.n available)
    (hm : activeMass H J ≤ G.step) :
    H.rank (A H.carrier J.card) ∈ (G.test (slot G H J)).points ∧
    H.rank (B H.carrier J.card) ∈ (G.test (slot G H J)).points := by
  obtain ⟨hl,el⟩ := offset_bound (I := G.base) ha (A_ideal (P := H.carrier) (t := J.card))
  obtain ⟨hu,eu⟩ := offset_bound (I := G.base) ha (B_ideal (P := H.carrier) (t := J.card))
  have he := rank_gap H.weight H.shift U_gap (A_subset_B J.card_le_univ)
  change H.rank (B H.carrier J.card) =
    H.rank (A H.carrier J.card) + (activeMass H J:ℤ) at he
  constructor
  · rw [← el]
    exact G.range_mem hl le_rfl (Nat.le_add_right _ _)
  rw [← eu]
  unfold slot
  exact G.range_mem hu (by omega) (by omega)

theorem slot_count (ha : H.Admissible G.base.l G.base.n available)
    (hd : Y ⊆ WeightedPoset.ideals H.carrier)
    (hm : ∀ J ∈ Y, activeMass H J ≤ G.step) (j : ℕ) :
    (Y.filter (fun K => slot G H K = j)).card ≤
      idealMax (G.test j).l (G.test j).n available := by
  let T := Y.filter fun K => slot G H K = j
  rcases T.eq_empty_or_nonempty with h | ht
  · change T.card ≤ _
    rw [h,card_empty]
    exact Nat.zero_le _
  obtain ⟨X, hx, hmin⟩ := T.exists_min_image Finset.card ht
  obtain ⟨Y, hy, hmax⟩ := T.exists_max_image Finset.card ht
  have hxy := hmin Y hy
  have hsub : T ⊆ hull H.carrier X.card Y.card := by
    intro K hk
    exact band_hull Y.card_le_univ
      (mem_band.mpr ⟨hd (mem_filter.mp hk).1,hmin K hk,hmax K hk⟩)
  apply (card_le_card hsub).trans
  refine (hull_card hxy Y.card_le_univ).le.trans ?_
  suffices hc : (subcandidate H X.card Y.card).Admissible (G.test j).l (G.test j).n
      available from hc.le_idealMax
  intro K hk
  obtain ⟨L,hl,he⟩ := subcandidate_lift (H := H) hxy Y.card_le_univ K hk
  obtain ⟨hi,hleft,hright⟩ := mem_hull.mp hl
  rw [he]
  have hlo := (endpoints ha (hm X (mem_filter.mp hx).1)).1
  have hhi := (endpoints ha (hm Y (mem_filter.mp hy).1)).2
  rw [(mem_filter.mp hx).2] at hlo
  rw [(mem_filter.mp hy).2] at hhi
  refine ⟨(Window.mem_points.mp hlo).1.trans ?_,
    lt_of_le_of_lt ?_ (Window.mem_points.mp hhi).2, (ha L hi).2.2⟩
  · exact add_le_add le_rfl (Int.ofNat_le.mpr (WeightedPoset.mass_mono _ hleft))
  · exact add_le_add le_rfl (Int.ofNat_le.mpr (WeightedPoset.mass_mono _ hright))

theorem count_short (ha : H.Admissible G.base.l G.base.n available)
    (hd : Y ⊆ WeightedPoset.ideals H.carrier)
    (hm : ∀ J ∈ Y, activeMass H J ≤ G.step) :
    Y.card ≤ ∑ j ∈ slots G, idealMax (G.test j).l (G.test j).n available := by
  have hmap : ∀ J ∈ Y, slot G H J ∈ slots G := by
    intro J hJ
    refine mem_image.mpr ⟨offset G.base H (A H.carrier J.card),mem_range.mpr ?_,rfl⟩
    exact (offset_bound (I := G.base) ha A_ideal).1
  have eq : ∑ j ∈ slots G, (Y.filter (fun K => slot G H K = j)).card = Y.card := by
    simpa using sum_fiberwise_of_maps_to hmap (fun _ => (1:ℕ))
  exact eq.ge.trans (sum_le_sum fun j _ => slot_count ha hd hm j)

#print axioms endpoints
#print axioms slot_count
#print axioms count_short
end LongProgression
