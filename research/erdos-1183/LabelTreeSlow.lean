import LabelTreeUpper
import RealizedLabelsSlow

/-!
# Dyadic blocks for actual slow letters

The site type may carry any extra prefix data. It need only project to
the realized slow alphabet. An ordinary progression gives one introductory
block for every permitted choice of positions and every prefix stage.
The same conclusion holds across different records sharing an anchor,
including an anchor that does not occur in the final support.
-/

set_option autoImplicit false
open Finset RealizedLabels StageRaw
open scoped Classical
noncomputable section

namespace LabelTree

variable {V σ γ : Type} [Fintype σ] {N m k x d : ℕ}
  {S : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}
  {c : ForcedWord.Config}

abbrev projected (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ)
    (f : V → Sites N (slow S M)) (r : ℝ) (u : V) :=
  upper S M r (f u)

theorem projected_nested (f : V → Sites N (slow S M)) : Nested (projected S M f) :=
  fun _ _ h _ _ e => upper_mono S M h e

theorem projected_exists [Fintype V] (f : V → Sites N (slow S M)) :
    ∃ o : LinearOrder V, letI := o; Nonempty (Realization (levels (projected S M f))) :=
  upper_exists (projected_nested f)

theorem intro_strict (hm : 1 ≤ m) : (m : ℝ) ^ (1.001 : ℝ) < introCut m := by
  have hv : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold introCut
  linarith only [Real.rpow_pos_of_pos hv (1.001 : ℝ)]

/-- The comparison is on the actual site alphabet, with the same
real subscript used to introduce the row. -/
theorem upper_ordinary (hr : Retained c S M) (hm : 1 ≤ m)
    (ho : c.ordinary m x d k) (hf : ForcedWord.Inside N x d k)
    {i j : ℕ} (hi : i < k) (hj : j < k) :
    upper S M (introCut m) (site N (slow S M) (x+i*d)) =
      upper S M (introCut m) (site N (slow S M) (x+j*d)) :=
  (upper_eq S M _ (hf i hi) (hf j hj)).mpr
    (hr.high_of_agree (ordinary_agree ho hi hj (intro_strict hm)))

namespace Realization

variable [LinearOrder V] {f : V → Sites N (slow S M)}
  (R : Realization (levels (projected S M f))) {T : Finset V}

theorem ordinary (hr : Retained c S M) (hm : 1 ≤ m)
    (ho : c.ordinary m x d k) (hf : ForcedWord.Inside N x d k)
    (ht : ∀ u ∈ T, ∃ i < k, f u = site N (slow S M) (x+i*d)) :
    ∀ u ∈ T, ∀ v ∈ T, R.p (introCut m) u = R.p (introCut m) v := by
  intro u hu v hv
  obtain ⟨i,hi,hui⟩ := ht u hu
  obtain ⟨j,hj,hvj⟩ := ht v hv
  apply R.same (projected_nested f) le_rfl
  unfold projected
  rw [hui,hvj]
  exact upper_ordinary hr hm ho hf hi hj

theorem internal (hr : Retained c S M) (hm : 1 ≤ m) (hc : c.start ≤ m)
    (ho : c.internal m x d k) (hf : ForcedWord.Inside N x d k)
    (ht : ∀ u ∈ T, ∃ i < k, f u = site N (slow S M) (x+i*d)) :
    ∀ u ∈ T, ∀ v ∈ T, R.p (introCut m) u = R.p (introCut m) v :=
  R.ordinary hr hm (c.internal_ordinary hc ho) hf ht

/-- A common slow anchor suffices even with different origins,
steps, lengths and projections at the selected stage. -/
theorem common_anchor (hr : Retained c S M) (hm : 1 ≤ m)
    (a : Sites N (slow S M))
    (ht : ∀ u ∈ T, ∃ x d k, c.ordinary m x d k ∧ ForcedWord.Inside N x d k ∧
      (∃ i < k, f u = site N (slow S M) (x+i*d)) ∧
      (∃ j < k, a = site N (slow S M) (x+j*d))) :
    ∀ u ∈ T, ∀ v ∈ T, R.p (introCut m) u = R.p (introCut m) v := by
  have through (u : V) (hu : u ∈ T) :
      upper S M (introCut m) (f u) = upper S M (introCut m) a := by
    obtain ⟨x,d,k,ho,hf,⟨i,hi,hui⟩,j,hj,haj⟩ := ht u hu
    rw [hui,haj]
    exact upper_ordinary hr hm ho hf hi hj
  intro u hu v hv
  exact R.same (projected_nested f) le_rfl ((through _ hu).trans (through _ hv).symm)

theorem upper_separated {n : ℕ} (hm : 1 ≤ m)
    (hs : (m : ℝ) ^ (0.76 : ℝ) / 2 ≤ n ∨
      Set.InjOn (fun u => upper S M ((m : ℝ) ^ (0.80 : ℝ)) (f u)) T) :
    SeparatedAt R.p n m T :=
  R.separated (projected_nested f) hm hs

end Realization

#print axioms projected_exists
#print axioms Realization.ordinary
#print axioms Realization.internal
#print axioms Realization.common_anchor
#print axioms Realization.upper_separated

end LabelTree
