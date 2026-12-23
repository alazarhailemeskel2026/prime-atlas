import ForcedWordThrough

/-!
# Restricting labels to finite experiments

The literal enlarged letters can have infinitely many coordinates.
Any coding preserving and reflecting equality at the sites of [0,N)
has the same word-incidence bounds. Both the slow and enlarged labels
can be changed, with no assumptions on their values outside [0,N).
No cardinality penalty is needed, even when a prescribed code has no
site in the interval.
-/

set_option autoImplicit false
open Finset GeoLabel
open scoped Classical
noncomputable section

namespace ForcedWord
namespace Through

variable {V V' L L' : Type} {v : ℕ → V} {v' : ℕ → V'} {slow : ℕ → L} {slow' : ℕ → L'}
  {c : Config} {N m k : ℕ} {C p : ℝ} {z y : Start}

private theorem empty_cover {α B : Type} {P : α → Prop} {f : α → B} {b : ℝ}
    (h : ¬∃ z, P z) : Bits P f b :=
  ⟨0, ⟨∅, by simp, fun z hz => (h ⟨z,hz⟩).elim⟩, by rw [Nat.cast_zero]; positivity⟩

theorem Whole.transport (h : Whole c N v C)
    (he : ∀ i < N, ∀ j < N, v i = v j ↔ v' i = v' j) :
    Whole c N v' C := by
  intro m hm k hk u
  by_cases hx : ∃ z, WholeAt c N v' m k u z
  · obtain ⟨z,hz⟩ := hx
    obtain ⟨i,hi,hiu⟩ := hz.anchor
    have hh : z.1 + i*z.2 < N := hz.fit i (mem_range.mp hi)
    have hp (y : Start) (hy : WholeAt c N v' m k u y) :
        WholeAt c N v m k (v (z.1+i*z.2)) y := by
      obtain ⟨j,hj,hju⟩ := hy.anchor
      exact ⟨hy.step,hy.fit,hy.ordinary,j,hj,(he _ (hy.fit j (mem_range.mp hj)) _ hh).mpr
        (hju.trans hiu.symm)⟩
    apply ((h m hm k hk _).restrict hp).determines
    intro a ha b hb hab
    funext j
    exact (he _ (ha.fit _ j.isLt) _ (hb.fit _ j.isLt)).mp (congrFun hab j)
  · exact empty_cover hx

theorem chosen_eq (hs : ∀ i < N, ∀ j < N, slow i = slow j ↔ slow' i = slow' j)
    (hf : Inside N z.1 z.2 k) (m : ℕ) :
    chosen slow m k z = chosen slow' m k z := by
  unfold chosen heavy
  apply filter_congr
  intro i hi
  have he : ((range k).filter fun j => slow (z.1+j*z.2) = slow (z.1+i*z.2)) =
      ((range k).filter fun j => slow' (z.1+j*z.2) = slow' (z.1+i*z.2)) :=
    filter_congr fun j hj =>
      hs _ (hf _ (mem_range.mp hj)) _ (hf _ (mem_range.mp hi))
  rw [he]

private theorem part_eq (hs : ∀ i < N, ∀ j < N, slow i = slow j ↔ slow' i = slow' j)
    (he : ∀ i < N, ∀ j < N, v i = v j ↔ v' i = v' j)
    (hz : Inside N z.1 z.2 k) (hy : Inside N y.1 y.2 k)
    (h : part v k (chosen slow m k) z = part v k (chosen slow m k) y) :
    part v' k (chosen slow' m k) z = part v' k (chosen slow' m k) y := by
  obtain ⟨hj,hv⟩ := Prod.mk.inj h
  unfold part
  rw [← chosen_eq (z := z) hs hz m, ← chosen_eq (z := y) hs hy m, hj]
  rw [Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext i
  by_cases hi : i.val ∈ chosen slow m k y
  · have ht := congrFun hv i
    have hz' : i.val ∈ chosen slow m k z := hj.symm ▸ hi
    rw [if_pos hz', if_pos hi] at ht
    rw [if_pos hi, if_pos hi]
    exact congrArg some ((he _ (hz _ i.isLt) _ (hy _ i.isLt)).mp (Option.some.inj ht))
  · rw [if_neg hi, if_neg hi]

theorem Heavy.transport (h : Heavy c N slow v p)
    (hs : ∀ i < N, ∀ j < N, slow i = slow j ↔ slow' i = slow' j)
    (he : ∀ i < N, ∀ j < N, v i = v j ↔ v' i = v' j) :
    Heavy c N slow' v' p := by
  intro m hm k hk u
  by_cases hx : ∃ z, HeavyAt c N slow' v' m k u z
  · obtain ⟨z,hz⟩ := hx
    obtain ⟨i,hi,hiu⟩ := hz.anchor
    have hh : z.1 + i*z.2 < N := hz.fit i (mem_range.mp (mem_filter.mp hi).1)
    have hp (y : Start) (hy : HeavyAt c N slow' v' m k u y) :
        HeavyAt c N slow v m k (v (z.1+i*z.2)) y := by
      obtain ⟨j,hj,hju⟩ := hy.anchor
      have hj' := hy.fit j (mem_range.mp (mem_filter.mp hj).1)
      have hc := chosen_eq (z := y) hs hy.fit m
      refine ⟨hy.step,hy.fit,hy.internal,?_,j,hc.symm ▸ hj,
        (he _ hj' _ hh).mpr (hju.trans hiu.symm)⟩
      change k ≤ 2*(chosen slow m k y).card
      rw [hc]
      exact hy.many
    apply ((h m hm k hk _).restrict hp).determines
    exact fun a ha b hb => part_eq (z := a) (y := b) hs he ha.fit hb.fit
  · exact empty_cover hx

#print axioms Whole.transport
#print axioms chosen_eq
#print axioms Heavy.transport

end Through
end ForcedWord
