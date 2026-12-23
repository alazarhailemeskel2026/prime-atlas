import PilotTransferProgression

/-!
# How the enlarged defect radius controls a whole interval

An elementary failure at one location is also an enlarged failure
when viewed from any location within B^100. Hence, if an interval
of at most d^100 ranks is not clean at d, every site carries weight
at least d^1000. This covers in particular the d^41 range used in
the short-interval estimates.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer
namespace DefectSystem

variable {S : DefectSystem} {J : Finset ℕ} {P : Profile} {x y z l : ℤ}
  {j d k N : ℕ}

private theorem change_center {E : ℤ → Profile → Prop} {span : ℕ}
    (h : LocalTest span E) (x y z : ℤ) (P : Profile) :
    E z (translate x P) ↔ E (x + z - y) (translate y P) := by
  apply h
  intro i _
  unfold translate
  congr 1
  ring

/-- A defect witnessed from x is visible with doubled radius from y. -/
theorem enlarged_near (h : S.elementary j (translate x P))
    (hxy : |x - y| ≤ (2 : ℤ) ^ (100 * j)) :
    S.enlarged j (translate y P) := by
  obtain ⟨z, hz, d, hd, hf⟩ := h
  obtain ⟨hl, hu⟩ := mem_offsets.mp hz
  obtain ⟨h₁, h₂⟩ := abs_le.mp hxy
  have hz' : x + z - y ∈ origins 2 j := by
    apply mem_offsets.mpr
    push_cast at hl hu ⊢
    omega
  rcases hf with ⟨k, hk, hlong⟩ | ⟨k, hk, hshort⟩
  · exact long_defect hz' hd hk ((change_center (long_local _ _ _ _) x y z P).mp hlong)
  · exact window_defect hz' hd hk ((change_center (window_local _ _ _ _) x y z P).mp hshort)

/-- Cleanliness at every site of an interval. -/
def CleanOn (S : DefectSystem) (J : Finset ℕ) (d : ℕ) (l : ℤ) (N : ℕ)
    (P : Profile) : Prop := ∀ x ∈ sites l N, S.Clean J d (translate x P)

theorem weight_of_not_clean (h : ¬ S.CleanOn J d l N P) (hn : N ≤ d ^ 100)
    (hy : y ∈ sites l N) : (d : ℝ) ^ 1000 ≤ S.weight J (translate y P) := by
  have hex : ∃ x ∈ sites l N, ∃ j ∈ J, d ≤ 2 ^ j ∧ S.elementary j (translate x P) := by
    by_contra hfail
    exact h fun x hx j hj hd hf => hfail ⟨x, hx, j, hj, hd, hf⟩
  obtain ⟨x, hx, j, hj, hd, hf⟩ := hex
  have hdist : |x - y| ≤ (N : ℤ) := by
    obtain ⟨h₁, h₂⟩ := mem_sites.mp hx
    obtain ⟨h₃, h₄⟩ := mem_sites.mp hy
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hh : N ≤ 2 ^ (100 * j) := by
    rw [Nat.mul_comm, pow_mul]
    exact hn.trans (Nat.pow_le_pow_left hd _)
  have he := enlarged_near hf (hdist.trans (by exact_mod_cast hh))
  apply le_trans _ (weight_of_enlarged hj he)
  rw [Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _

end DefectSystem
#print axioms DefectSystem.enlarged_near
#print axioms DefectSystem.weight_of_not_clean

end PilotTransfer
