import BooleanBound

namespace GJ
noncomputable section

variable {α ι : Type*} [Fintype α]

/-- A Boolean point lies in the intersection when every affine form
takes one of the two allowed values. -/
def Valid (a : ι → α → ℝ) (b : ι → ℝ) (x : α → Bool) : Prop :=
  ∀ i, b i + value (a i) x = 0 ∨ b i + value (a i) x = 1

/-- The finite set of valid inputs. The family of forms may be infinite. -/
def hits (a : ι → α → ℝ) (b : ι → ℝ) : Finset (α → Bool) := by
  classical
  exact Finset.univ.filter (Valid a b)

@[simp] theorem mem_hits (a : ι → α → ℝ) (b : ι → ℝ) (x : α → Bool) :
    x ∈ hits a b ↔ Valid a b x := by
  classical
  simp [hits]

end
end GJ
