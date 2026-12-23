import GeoLabelIndex
import GeoLabelMesh

/-!
# Repeated enlarged letters on any progression

Section 13, norm-label lemma, part 1. This result uses the geometric
subsequence, scales, meshes and norm floors of the paper. It includes
the restriction to indices at least m^0.9 and an arbitrary initial
truncation of the geometric subsequence. Only the recorded Y cells and
norm labels on the retained indices are needed. Additional data, such as
X cells or auxiliary bins, can refine the letters without increasing
multiplicity. The step and start may even be real.
-/

set_option autoImplicit false

namespace GeoLabel

open Finset Filter

noncomputable section

/-- The actual centered cells together with the integral norm label. -/
def normKey (ℓ : ℕ) (x d : ℝ) (j : ℕ) :
    (Fin (dim ℓ) → Test ℓ → Prop) × ℤ :=
  ((fun t => yCell ℓ (Y (grid ℓ) (coeff ℓ) (radix ℓ) x d j t)),
    normLabel (grid ℓ) (coeff ℓ) (radix ℓ) x d (dim ℓ) j)

/-- Multiplicity already holds with this subset of the upper letter. -/
theorem upper_six (T : ℝ) (j₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (x d : ℝ) (k : ℕ), 2^(m-1) < d → d ≤ 2^m →
    (k:ℝ) ≤ T * m → ∀ J : Finset ℕ, (∀ a ∈ J, a < k) →
      (∀ j ≥ j₀, (m:ℝ)^(0.9:ℝ) ≤ index j →
        ∀ a ∈ J, ∀ b ∈ J, normKey (index j) x d a = normKey (index j) x d b) →
      J.card ≤ 6 := by
  filter_upwards [eventually_precision T j₀] with m hm
  obtain ⟨j, hj, hi, hL, hP⟩ := hm
  intro x d k h₁ h₂ h₃ J hJ hK
  have hk := hK j hj hi
  apply norm_multiplicity (x:=x) (hP d k h₁ h₂ h₃) hJ
  · intro a ha b hb t
    exact cell_diameter (by exact_mod_cast hL.base : 1 ≤ index j)
      (center_mem _) (congrFun (congrArg Prod.fst (hk a ha b hb)) t)
  · exact fun a ha b hb => congrArg Prod.snd (hk a ha b hb)

/-- Any enlargement that retains the upper part of the geometric key
satisfies the paper's stated bound eight. Frequencies are arbitrary. -/
theorem upper_eight (T : ℝ) (j₀ : ℕ) {α : Type*} [DecidableEq α] :
    ∀ᶠ m : ℕ in atTop, ∀ (x d : ℝ) (k : ℕ), 2^(m-1) < d → d ≤ 2^m →
    (k:ℝ) ≤ T * m → ∀ K : ℕ → α,
      (∀ j ≥ j₀, (m:ℝ)^(0.9:ℝ) ≤ index j →
        ∀ a < k, ∀ b < k, K a = K b → normKey (index j) x d a = normKey (index j) x d b) →
      ∀ v : α, ((range k).filter (fun a => K a = v)).card ≤ 8 := by
  filter_upwards [upper_six T j₀] with m hm
  intro x d k h₁ h₂ h₃ K hK v
  apply le_trans _ (by decide : 6 ≤ 8)
  apply hm x d k h₁ h₂ h₃
  · exact fun _ ha => mem_range.mp (mem_filter.mp ha).1
  · intro j hj h a ha b hb
    obtain ⟨ha₁, ha₂⟩ := mem_filter.mp ha
    obtain ⟨hb₁, hb₂⟩ := mem_filter.mp hb
    exact hK j hj h a (mem_range.mp ha₁) b (mem_range.mp hb₁) (ha₂.trans hb₂.symm)

#print axioms upper_six
#print axioms upper_eight

end
end GeoLabel
