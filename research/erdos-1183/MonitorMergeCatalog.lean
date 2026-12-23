import MonitorMergeSide
import MarkerRealRecords
import ForcedWordStage

/-!
# A finite collection containing every necessary word and side

All six coordinates of a valid run with a genuine subinterval are
strictly less than the interval length. The box can therefore be
fixed before labeling the interval. For a repeat, the longer side
can be chosen before testing the heavy proportion. A side whose
heavy proportion is less than one half belongs to the marker input.
-/

set_option autoImplicit false
open Finset ForcedWord MarkerReal
open scoped Classical
noncomputable section

namespace MonitorMerge

def box (N : ℕ) : Finset Run :=
  let A := range N
  (A ×ˢ A ×ˢ A ×ˢ A ×ˢ A ×ˢ A).image fun y =>
    ⟨y.1,y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2.1,y.2.2.2.2.2⟩

theorem in_box {a : Run} {c : ForcedWord.Config} {N M : ℕ}
    (h : a.Valid c N M) (hi : a.off + a.len ≤ a.k) : a ∈ box N := by
  have hl := h.length
  have hxd : a.x + a.d < N := by simpa [Run.pos] using h.fits 1 (by omega)
  have hshort := h.short
  have hm := h.step.1
  have ht : a.m - 1 < 2^(a.m-1) := Nat.lt_two_pow_self
  refine mem_image.mpr ⟨(a.m,a.x,a.d,a.k,a.off,a.len),?_,rfl⟩
  simp only [mem_product,mem_range]
  omega

variable {L : Type} (E : Experiment L)

def Complete : Prop :=
  ∀ a : Run, a.Valid E.c E.N E.M → a.off + a.len ≤ a.k → a ∈ E.runs

theorem complete_of_box (h : E.runs = box E.N) : Complete E := by
  intro a ha hi
  rw [h]
  exact in_box ha hi

theorem cut_letter (a : Run) (z : Fin a.len) :
    (E.cut a).letter z.val = E.slow (a.start + z.val*a.d) := by
  rw [Run.pos_shift]
  simp only [Experiment.cut,if_pos z.isLt]

def regular (m x d k : ℕ) : Prop :=
  ¬ E.same ⟨m,x,d,k,0,k⟩ ((m:ℝ)/E.ratio)

variable [DecidableEq L]

theorem cut_many (a : Run) (h : ¬Many E.slow a.m a.start a.d a.len) :
    a.len ≤ 2*((E.cut a).segment.keep).card := by
  let T := (E.cut a).segment.keep
  let val : Fin a.len → ℕ := Fin.val
  have hm : light E.slow a.m a.start a.d a.len ⊆ T.image val := by
    intro z hz
    obtain ⟨hz,hh⟩ := mem_sdiff.mp hz
    let x : Fin a.len := ⟨z,mem_range.mp hz⟩
    refine mem_image.mpr ⟨x,?_,rfl⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (((univ : Finset (Fin a.len)).filter (fun i =>
      (E.cut a).letter i.val = (E.cut a).letter x.val)).card:ℝ) ≤ (a.m:ℝ)^(4/100:ℝ)
    by_contra! hbig
    apply hh
    refine mem_filter.mpr ⟨hz,hbig.trans_le (Nat.cast_le.mpr ?_)⟩
    refine card_le_card_of_injOn val ?_ Fin.val_injective.injOn
    intro i hi
    have he := (mem_filter.mp hi).2
    rw [cut_letter,cut_letter] at he
    simp only [Finset.mem_coe,mem_filter]
    exact ⟨mem_range.mpr i.isLt,he⟩
  exact (light_size h).trans (Nat.mul_le_mul_left _ ((card_le_card hm).trans card_image_le))

theorem classify (hE : Complete E) {m x d k : ℕ}
    (hm : E.M ≤ m) (hk : 2 ≤ k) (hmain : E.c.Main m k)
    (hd : AtScale m d) (hfit : Inside E.N x d k) (ho : E.c.ordinary m x d k) :
    (⟨m,x,d,k,0,k⟩ : Run) ∈ E.words ∨
      ∃ i v : ℕ, i + v ≤ k ∧ k ≤ 2*v ∧ E.c.internal m (x+i*d) d v ∧
        (¬Many E.slow m (x+i*d) d v → (⟨m,x,d,k,i,v⟩ : Run) ∈ E.sides) := by
  have valid (i v : ℕ) : (⟨m,x,d,k,i,v⟩ : Run).Valid E.c E.N E.M :=
    ⟨hm,hk,hmain,hd,hfit,ho⟩
  by_cases h : E.repeated ⟨m,x,d,k,0,k⟩
  · right
    obtain ⟨i,v,hv,hl,hi,_⟩ := longest_side E.c (x := x) hd hmain
    refine ⟨i,v,hv,hl,hi,?_⟩
    intro hfew
    exact mem_filter.mpr ⟨hE _ (valid i v) hv,valid i v,h,hv,hl,hi,
      cut_many E ⟨m,x,d,k,i,v⟩ hfew⟩
  · left
    exact mem_filter.mpr ⟨hE _ (valid 0 k) (Nat.zero_add k).le,valid 0 k,h⟩

#print axioms in_box
#print axioms classify
end MonitorMerge