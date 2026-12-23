import GeoLabelUpper
import ForcedWordFamily

/-!
# Supplying the geometric input for the forced-word family

An enlarged letter that retains the centered cells and norm floor at
every retained geometric index satisfies the multiplicity field of
the forced-word construction. The threshold depends on the length
multiplier and the first geometric index, independently of the interval
length, further labels, and auxiliary frequency choices.
-/

set_option autoImplicit false

namespace GeoLabel

open Filter Finset
open scoped Classical

noncomputable section

/-- Minimal geometric content of the enlarged letter at n. -/
def geometricNorms (j₀ n : ℕ) (j : ℕ) (_ : j₀ ≤ j) :=
  normKey (index j) n 0 0

private theorem point_eq (ℓ x d i : ℕ) :
    normKey ℓ (x + i*d : ℕ) 0 0 = normKey ℓ x d i := by
  simp [normKey, normLabel, energy, Y, phase]

/-- Uniform over all intervals and all refinements of the geometric key. -/
theorem forced_multiplicity (B j₀ : ℕ) :
    ∃ M : ℕ, ∀ c : ForcedWord.Config, c.B = B → M ≤ c.start →
      ∀ (V : Type) (v : ℕ → V), (∀ n r, v n = v r →
        geometricNorms j₀ n = geometricNorms j₀ r) →
      ∀ N, ForcedWord.Multiplicity c N v := by
  obtain ⟨M, hm⟩ := eventually_atTop.mp (upper_six B j₀)
  refine ⟨M, ?_⟩
  intro c hB hM V v hv N m x d k hs hd _ hk u
  have h₁ : (2:ℝ)^(m-1) < d := by exact_mod_cast hd.1
  have h₂ : (d:ℝ) ≤ 2^m := by exact_mod_cast hd.2
  have h₃ : (k:ℝ) ≤ (B:ℝ) * m := by
    unfold ForcedWord.Config.h at hk
    rw [hB] at hk
    exact_mod_cast hk
  apply le_trans _ (by decide : 6 ≤ 8)
  apply hm m (hM.trans hs) x d k h₁ h₂ h₃
  · exact fun _ ha => mem_range.mp (mem_filter.mp ha).1
  · intro j hj _ a ha b hb
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    rw [← point_eq, ← point_eq]
    exact congrFun (congrFun (hv _ _ he) j) hj

#print axioms forced_multiplicity

end
end GeoLabel
