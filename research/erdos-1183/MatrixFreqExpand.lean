import MatrixFreqCatalog

/-!
# First active scale in a finite product of tests

Remove the constant terms of a single test while retaining all terms
at the other scales. The product expands with no increase in absolute
coefficient mass. Every surviving term has a nonzero individual
frequency at the designated scale.
-/

set_option autoImplicit false

universe u v w
namespace MatrixFreq
noncomputable section
open Finset MatrixLabel

/-- Delete a frequency-zero term only at the selected scale. -/
def edited {κ : Type v} [Fintype κ] (A : Test.{u,v} κ) (k l : ℕ) (a : A.Term) : ℂ :=
  if k = l then (if ∀ i, A.freq a i = 0 then 0 else A.coeff a) else A.coeff a

theorem edited_norm {κ : Type v} [Fintype κ] (A : Test.{u,v} κ) (k l : ℕ) (a : A.Term) :
    ‖edited A k l a‖ ≤ ‖A.coeff a‖ := by
  unfold edited
  split
  · split
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  · exact le_rfl

theorem edit_value {κ : Type v} [Fintype κ] (A : Test.{u,v} κ) (k l : ℕ) (θ : κ → ℝ) :
    (if k = l then A.value θ - A.mean else A.value θ) =
      ∑ a, edited A k l a * chi (∑ i, (A.freq a i:ℝ) * θ i) := by
  by_cases h : k = l
  · rw [if_pos h,Test.value,Test.mean,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases he : ∀ i, A.freq a i = 0
    · simp [edited,h,he]
    · simp only [edited,if_pos h,if_neg he,sub_zero]
  · simp only [edited,if_neg h,Test.value]

namespace Catalog
variable {κ : Type v} (C : Catalog.{u,v,w} κ) {T : Finset ℕ}

/-- A mode chooses one Fourier term at each scale. -/
abbrev Mode (c : C.Pick T) := ∀ j : T, (C.test j.val (c j)).Term

def hz (c : C.Pick T) (a : C.Mode c) (j : T) (i : κ) :=
  (C.test j.val (c j)).freq (a j) i

variable [Fintype κ]

def coeff (c : C.Pick T) (l : ℕ) (a : C.Mode c) : ℂ :=
  ∏ j : T, edited (C.test j.val (c j)) j.val l (a j)

def pulse {ι : Type*} {N : ℕ} (c : C.Pick T) (a : C.Mode c)
    (idx : ℕ → ι) (v : ι → κ → Fin N) : ℝ :=
  ∑ j : T, ∑ i, (C.hz c a j i : ℝ) * C.theta idx v j.val i

def wave {ι : Type*} {N : ℕ} (c : C.Pick T) (l : ℕ) (idx : ℕ → ι)
    (v : ι → κ → Fin N) (x : ℝ) : ℂ :=
  ∏ j : T, if j.val = l then
      (C.test j.val (c j)).value (fun i => x*C.theta idx v j.val i) -
        (C.test j.val (c j)).mean
    else (C.test j.val (c j)).value (fun i => x*C.theta idx v j.val i)


theorem wave_expand {ι : Type*} {N : ℕ} (c : C.Pick T) (l : ℕ)
    (idx : ℕ → ι) (v : ι → κ → Fin N) (x : ℝ) :
    C.wave c l idx v x =
      ∑ a : C.Mode c, C.coeff c l a * chi (x * C.pulse c a idx v) := by
  unfold wave
  simp_rw [edit_value]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib,← chi_sum]
  unfold coeff pulse hz
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem coeff_mass (c : C.Pick T) (l : ℕ) :
    (∑ a : C.Mode c, ‖C.coeff c l a‖) ≤ C.mass T c := by
  unfold mass Test.mass
  rw [Fintype.prod_sum]
  refine sum_le_sum fun a _ => ?_
  rw [coeff,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => edited_norm _ _ _ _

theorem active {c : C.Pick T} {l : ℕ} {a : C.Mode c} (hl : l ∈ T)
    (ha : C.coeff c l a ≠ 0) :
    ∃ i, C.hz c a ⟨l,hl⟩ i ≠ 0 := by
  by_contra! h
  apply ha
  apply prod_eq_zero (mem_univ (⟨l,hl⟩ : T))
  simp only [edited]
  exact if_pos h

#print axioms wave_expand
#print axioms coeff_mass
#print axioms active
end Catalog
end
end MatrixFreq