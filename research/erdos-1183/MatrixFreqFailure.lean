import MatrixFreqError

/-!
# Simultaneous discrete frequencies for the matrix tests

For sufficiently large m each valid catalog has exceptional fraction
at most 1/(m(m+1)). This is uniform in all the other parameters, including
the interval origin, the choice of residue, the number of coordinates,
and the grid denominator N ≥ 2^m. The last lemma permits exclusion of a
second family of events at the same cost for each window size.
-/

set_option autoImplicit false

universe u v w
namespace MatrixFreq
noncomputable section
open Finset

def minWindow : ℕ := Classical.choose layer_sum

namespace Catalog

variable {κ : Type v} (C : Catalog.{u,v,w} κ) [Fintype κ] [DecidableEq κ]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ℕ} {m U N : ℕ}

theorem failure (h : C.Valid S m U) (hm : minWindow ≤ m)
    (idx : ℕ → ι) (hi : Set.InjOn idx ↑S) (hN : (2:ℕ)^m ≤ N) :
    ((C.bad (N:=N) S m U idx).card:ℝ) ≤ allowance m * Fintype.card (Space ι κ N) := by
  let Z (z : Space ι κ N) := ∑ l ∈ S, C.deviation S m U idx z l
  let B : Finset (Space ι κ N) := C.bad S m U idx
  have hsum := Classical.choose_spec layer_sum m hm S h.below h.range
  have hp (z : Space ι κ N) : 0 ≤ Z z :=
    sum_nonneg fun l hl => C.deviation_nonneg h hl idx z
  have hb : ∀ z ∈ B, 1 ≤ Z z := by
    intro z hz
    by_contra! he
    exact (C.not_mem_bad.mpr (C.good_of_deviation h idx z he.le)) hz
  calc
    _ = ∑ _z ∈ B, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ z ∈ B, Z z := sum_le_sum hb
    _ ≤ ∑ z, Z z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hp z)
    _ ≤ (∑ l ∈ S, layer m l) * Fintype.card (Space ι κ N) := by
      unfold Z
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun l hl => C.deviation_total h hl idx hi hN
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)

theorem simultaneous (J : Finset ℕ) (scales : ℕ → Finset ℕ) (cap : ℕ → ℕ)
    (idx : ℕ → ι) (F : ℕ → Finset (Space ι κ N)) (hp : 0 < N)
    (hm : ∀ m ∈ J, max minWindow 3 ≤ m)
    (h : ∀ m ∈ J, C.Valid (scales m) m (cap m))
    (hi : ∀ m ∈ J, Set.InjOn idx ↑(scales m))
    (hN : ∀ m ∈ J, (2:ℕ)^m ≤ N)
    (hF : ∀ m ∈ J, ((F m).card:ℝ) ≤ allowance m * Fintype.card (Space ι κ N)) :
    ∃ z : Space ι κ N, ∀ m ∈ J, z ∉ F m ∧ C.Good (scales m) m (cap m) idx z := by
  letI : Nonempty (Space ι κ N) := ⟨fun _ _ => ⟨0,hp⟩⟩
  obtain ⟨z,hz⟩ := joint_good J F (fun m => C.bad (scales m) m (cap m) idx)
    (fun m hj => (max_le_iff.mp (hm m hj)).2) hF
    (fun m hj => C.failure (h m hj) (max_le_iff.mp (hm m hj)).1 idx (hi m hj) (hN m hj))
  exact ⟨z,fun m hj => ⟨(hz m hj).1,C.not_mem_bad.mp (hz m hj).2⟩⟩

#print axioms failure
#print axioms simultaneous
end Catalog
end
end MatrixFreq