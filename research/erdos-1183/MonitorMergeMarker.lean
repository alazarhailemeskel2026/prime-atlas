import LocalDeletionSection
import ForcedWordBalance

/-!
# Counting late markers on light positions

A slow letter can occur more than once in a segment. Within a row it
occurs at most once by properness of the row map. The bound on each row
therefore adds up to a bound on positions with multiplicity. This
argument uses the assigned marker bounds alone.
-/

set_option autoImplicit false
open Finset LocalDeletion LocalDeletion.Marker.Data
open ForcedWord (mark)
open scoped Classical
noncomputable section

namespace MonitorMerge

theorem mark_sum {ι : Type} (T : Finset ι) (r : ι → Prop) [DecidablePred r] :
    (∑ i ∈ T, mark (r i)) = ((T.filter r).card:ℝ) := by
  calc
    _ = ∑ i ∈ T, if r i then (1:ℝ) else 0 :=
      sum_congr rfl (fun i _ => by by_cases h : r i <;> simp [mark,h])
    _ = _ := by rw [← sum_filter]; simp

variable {L : Type} [DecidableEq L] {T : Segment L}
  {f : ↥T.keep → Fin T.M} {J : L → ℕ} {β : ℝ}

theorem row_marker (hf : T.Good f) (j : Fin T.M) (h : few J β (T.line f j)) (q : ℕ) :
    (∑ i ∈ Partition.row f j, mark (q < J (T.label i))) ≤
      (Partition.row f j).card * β := by
  have hi : Set.InjOn T.label (Partition.row f j) := by
    intro x hx y hy e
    exact hf.1 x y e ((Partition.mem_row.mp hx).trans (Partition.mem_row.mp hy).symm)
  have ht := h.late q
  rw [hf.width j] at ht
  simp only [Segment.line,filter_image] at ht
  rw [card_image_of_injOn (hi.mono (filter_subset _ _))] at ht
  rw [mark_sum]
  exact ht

theorem pool_marker (hf : T.Good f) (h : ∀ j, few J β (T.line f j)) (q : ℕ) :
    (∑ i, mark (q < J (T.label i))) ≤ Fintype.card ↥T.keep * β := by
  have hmap : Set.MapsTo f (↑(univ : Finset ↥T.keep)) (↑(univ : Finset (Fin T.M))) :=
    fun _ _ => mem_univ _
  have hc : (∑ j, ((Partition.row f j).card:ℝ)) = Fintype.card ↥T.keep := by
    simpa [Partition.row] using sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))
  rw [← sum_fiberwise_of_maps_to hmap]
  exact (sum_le_sum (fun j _ => row_marker hf j (h j) q)).trans_eq
    (by rw [← sum_mul,hc])

#print axioms row_marker
#print axioms pool_marker
end MonitorMerge
