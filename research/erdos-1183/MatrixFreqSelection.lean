import MatrixFreqCatalog
import MatrixFreqUniform
import MatrixFreqResidues

/-!
# Simultaneous selection criterion

The same assignment of frequencies must work for all the listed tests,
translations, moduli, and every window of the specified minimum length.
The exceptional set is a subset of a finite assignment space, even
though the number of conditions it encodes can be infinite.
-/

set_option autoImplicit false

universe u v w
namespace MatrixFreq
noncomputable section
open Finset

namespace Catalog
variable {κ : Type v} (C : Catalog.{u,v,w} κ) [Fintype κ] {ι : Type*} {N : ℕ}

def Good (S : Finset ℕ) (m U : ℕ) (idx : ℕ → ι) (z : Space ι κ N) : Prop :=
  ∀ (c : C.Pick S) (D d b : ℕ) (t : ℝ), 0 < D → D ≤ U → D ≤ d → (2:ℕ)^m ≤ 2*d →
    ‖∑ i ∈ residue d D b, C.output S c idx z (t+i)‖ ≤
      2 * ((residue d D b).card:ℝ) * C.budget S c

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]

open scoped Classical in
def bad (S : Finset ℕ) (m U : ℕ) (idx : ℕ → ι) : Finset (Space ι κ N) :=
  univ.filter fun z => ¬ C.Good S m U idx z

@[simp] theorem not_mem_bad {S : Finset ℕ} {m U : ℕ} {idx : ℕ → ι} {z : Space ι κ N} :
    z ∉ C.bad S m U idx ↔ C.Good S m U idx z := by
  classical
  simp [bad]

end Catalog
end
end MatrixFreq