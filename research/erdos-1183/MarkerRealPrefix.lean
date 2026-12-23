import MarkerRealRecords
import LabelPrefixCoords
import ForcedWordStage

/-!
# Positional realization and light positions

Both realized families use the same slow map as the stage keys.
The base map keeps the ordered record and does not choose a preferred
realization. For a segment the surviving indices are exactly the light
positions, in the original order within that segment.
-/

set_option autoImplicit false
open Finset LocalDeletion.Marker LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace MarkerReal.Experiment

variable {L V : Type} [DecidableEq L] (E : Experiment L)
  (K : LabelPrefix.Keys L V E.N) (hK : K.slow = E.slow)

def fullFamily (hK : K.slow = E.slow) : LabelPrefix.Family K E.W E.X where
  len w := w.val.len
  letter w := w.val.letter
  base := E.base
  start a := a.val.x
  step a := a.val.d
  fits a z hz := (E.word_ok a).1.fits z hz
  agrees a z hz := by rw [hK]; exact (E.at_full a hz).symm

def cutFamily (hK : K.slow = E.slow) : LabelPrefix.Family K E.D E.Y where
  len r := r.val.len
  letter r := r.val.letter
  base := E.sub
  start a := a.val.start
  step a := a.val.d
  fits a z hz := by
    change z < a.val.len at hz
    have h := (E.side_ok a).inside
    rw [Run.pos_shift]
    exact (E.side_ok a).valid.fits _ (by omega)
  agrees a z hz := by
    rw [hK,Run.pos_shift]
    exact (E.at_cut a hz).symm

omit [DecidableEq L] in
theorem full_distinct : (E.fullFamily K hK).Distinct := E.distinct

omit [DecidableEq L] in
theorem full_pos (a : E.X) (z : ℕ) :
    (E.fullFamily K hK).pos a z = a.val.pos z := rfl

theorem cut_pos (a : E.Y) (z : ℕ) :
    (E.cutFamily K hK).pos a z = a.val.pos (a.val.off + z) := a.val.pos_shift z

theorem sub_letter (a : E.Y) {z : ℕ} (hz : z < a.val.len) :
    (E.sub a).val.letter z = E.slow (a.val.start + z*a.val.d) := by
  rw [Run.pos_shift]
  exact E.at_cut a hz

theorem sub_mult (a : E.Y) (z : Fin a.val.len) :
    (E.piece (E.sub a)).multiplicity ((E.sub a).val.letter z.val) =
      ((range a.val.len).filter fun i =>
        E.slow (a.val.start+i*a.val.d) = E.slow (a.val.start+z.val*a.val.d)).card := by
  let F (i : Fin a.val.len) := (E.sub a).val.letter i.val = (E.sub a).val.letter z.val
  change (univ.filter F).card = _
  apply card_bij (fun i _ => i.val)
  · intro i hi
    have hv : (E.sub a).val.letter i.val = (E.sub a).val.letter z.val := (mem_filter.mp hi).2
    rw [E.sub_letter a i.isLt,E.sub_letter a z.isLt] at hv
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,hv⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have h := mem_range.mp hi
    refine ⟨⟨i,h⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    change (E.sub a).val.letter i = (E.sub a).val.letter z.val
    rwa [E.sub_letter a h,E.sub_letter a z.isLt]

def lightAt (a : E.Y) :=
  ForcedWord.light E.slow a.val.m a.val.start a.val.d a.val.len

theorem light_iff (a : E.Y) (z : Fin a.val.len) :
    z ∈ (E.piece (E.sub a)).keep ↔ z.val ∈ E.lightAt a := by
  have hz := mem_range.mpr z.isLt
  rw [Segment.keep,mem_filter,and_iff_right (mem_univ _)]
  change ((E.piece (E.sub a)).multiplicity ((E.sub a).val.letter z.val) : ℝ) ≤
    mult a.val.m ↔ _
  rw [E.sub_mult a z,lightAt,ForcedWord.light,mem_sdiff,and_iff_right hz,
    ForcedWord.heavy,mem_filter,and_iff_right hz,not_lt]
  apply iff_of_eq
  exact congrArg (fun T : Finset ℕ => (T.card:ℝ) ≤ mult a.val.m)
    (filter_congr_decidable (range a.val.len) (fun i =>
      E.slow (a.val.start+i*a.val.d) = E.slow (a.val.start+z.val*a.val.d)) _).symm

theorem light_image (a : E.Y) :
    univ.image (E.position (E.sub a)) = E.lightAt a := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (E.light_iff a i.val).mp i.property
  · intro hz
    have h : z < a.val.len := mem_range.mp (mem_sdiff.mp hz).1
    exact mem_image.mpr ⟨⟨⟨z,h⟩,(E.light_iff a _).mpr hz⟩,mem_univ _,rfl⟩

theorem light_size (a : E.Y) :
    (E.lightAt a).card = (E.piece (E.sub a)).keep.card := by
  rw [← E.light_image a,card_image_of_injective _ (E.position _).injective,
    card_univ,Fintype.card_coe]

theorem many_light (a : E.Y) :
    a.val.len ≤ 2*(E.lightAt a).card := by
  rw [E.light_size]
  exact (E.side_ok a).many

#print axioms fullFamily
#print axioms cutFamily
#print axioms many_light

end MarkerReal.Experiment
end