import MarkerRealPrefix
import MonitorMergeMarker

/-!
# Marker lateness in the original position sets

Full-word sites are distinct, and light sites are distinct separately
in each row of the cyclic partition. Summing the row inequalities
preserves multiplicities of equal slow letters occurring in different
rows. The resulting bound has the positional form used by the monitors.
-/

set_option autoImplicit false
open Finset LocalDeletion LocalDeletion.Partition LocalDeletion.Marker LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace MarkerReal

variable {I L : Type} [DecidableEq L]

theorem mark_image (A : Finset I) (g : I → L) (hg : Set.InjOn g (↑A : Set I))
    (J : L → ℕ) (t : ℕ) :
    (∑ i ∈ A, ForcedWord.mark (t < J (g i))) =
      (((A.image g).filter fun u => t < J u).card:ℝ) := by
  rw [MonitorMerge.mark_sum,filter_image,card_image_of_injOn (hg.mono (filter_subset _ _))]

namespace Experiment

variable (E : Experiment L)
  {B : ℕ → E.H → ℝ} {p : Constants} {β : ℝ} {e : ℕ → ℝ} {J : L → ℕ}
  {f : ∀ i, ↥(E.piece i).keep → Fin (E.piece i).M}

theorem word_late
    (h : Conclusion E.word E.piece B E.exceptional p β E.ratio e E.M J f) (a : E.X) :
    (∑ z ∈ range a.val.k, ForcedWord.mark
      (balance a.val.m < J (E.slow (a.val.x + z*a.val.d)))) ≤ β * (range a.val.k).card := by
  have he : (∑ z ∈ range a.val.k, ForcedWord.mark
      (balance a.val.m < J (E.slow (a.val.x + z*a.val.d)))) =
      ∑ z ∈ range (E.base a).val.len, ForcedWord.mark
        (balance a.val.m < J ((E.base a).val.letter z)) := by
    apply sum_congr rfl
    intro z hz
    exact congrArg (fun l => ForcedWord.mark (balance a.val.m < J l))
      (E.at_full a (mem_range.mp hz)).symm
  rw [he,mark_image _ _ (E.distinct (E.base a)),mul_comm β,card_range]
  apply (h.word_late (E.base a)).trans_eq
  change (((E.base a).val.sites.card:ℝ) * β) = _
  exact congrArg (fun n : ℕ => (n:ℝ)*β) (E.size (E.base a))

theorem piece_late
    (h : Conclusion E.word E.piece B E.exceptional p β E.ratio e E.M J f) (a : E.Y) :
    (∑ z ∈ E.lightAt a, ForcedWord.mark
      (balance a.val.m < J (E.slow (a.val.start + z*a.val.d)))) ≤ β * (E.lightAt a).card := by
  rw [E.light_size a,← E.light_image a,sum_image (E.position _).injective.injOn]
  have hh := MonitorMerge.pool_marker (h.valid (E.sub a)) (h.rows (E.sub a))
    (balance a.val.m)
  rw [Fintype.card_coe,mul_comm _ β] at hh
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro i _
  change ForcedWord.mark (balance a.val.m < J (E.slow (a.val.start + i.val.val*a.val.d))) =
    ForcedWord.mark (balance a.val.m < J ((E.sub a).val.letter i.val.val))
  rw [E.sub_letter a i.val.isLt]

#print axioms word_late
#print axioms piece_late

end Experiment
end MarkerReal
end