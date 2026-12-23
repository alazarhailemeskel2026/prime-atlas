import IncidenceMatches
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Matrix pair fibers at residue precision

A fixed class estimate with observations prescribed at two distinct
positions is retained modulo every admissible D. Taking D=1 supplies
the pair estimate. Restricting to the first two positions of a later
triple supplies the conditional input for cubic interpolation, without
conditioning on the occurrence of any collision.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace Incidence

variable {V Q : Type} {m d k x₀ : ℕ} {b e : ℝ} {U E : Finset (Fin d)}

/-- Here d is the number of starts as well as the progression step. -/
def start (x₀ : ℕ) (x : Fin d) : ℕ := x₀ + x.val

def Residues (m x₀ : ℕ) (E : Finset (Fin d)) (b e : ℝ) : Prop :=
  ∀ D : ℕ, 0 < D → (D : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ)/100) →
    ∀ r < D, (∑ x ∈ E with start x₀ x % D = r, (d:ℝ)⁻¹) ≤ (2:ℝ)^(-b + e) / D

/-- Frequencies for two observed letters, in one cell of starts. -/
def PairResidues (c : Fin d → Fin k → V) (m x₀ : ℕ) (U : Finset (Fin d)) (b e : ℝ) : Prop :=
  ∀ E ⊆ U, ∀ i j : Fin k, i < j →
    (∀ x ∈ E, ∀ y ∈ E, c x i = c y i ∧ c x j = c y j) →
    Residues m x₀ E b e

theorem card_of_mass {z : ℝ} (hd : 0 < d)
    (h : (∑ _x ∈ E, (d:ℝ)⁻¹) ≤ z) : (E.card:ℝ) ≤ d*z := by
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h
  rwa [mul_comm]

theorem Residues.one (h : Residues m x₀ E b e) (hd : 0 < d) :
    (E.card:ℝ) ≤ d * (2:ℝ)^(-b + e) := by
  have he : ((1:ℕ):ℝ) ≤ (2:ℝ)^((m:ℝ)/100) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  apply card_of_mass hd
  have h₁ := h 1 (by decide) he 0 (by decide)
  have h₂ : E.filter (fun x => start x₀ x % 1 = 0) = E := by
    ext x
    rw [mem_filter]
    exact and_iff_left (Nat.mod_one _)
  rw [h₂,Nat.cast_one,div_one] at h₁
  exact h₁

theorem PairResidues.fibers {c : Fin d → Fin k → V}
    (h : PairResidues c m x₀ U b e) (hd : 0 < d) :
    Fibers 2 c U (d * (2:ℝ)^(-b + e)) := by
  intro E hE u hu hh
  exact (h E hE (u 0) (u 1) (hu (by decide)) (fun x hx y hy =>
    ⟨hh x hx y hy 0, hh x hx y hy 1⟩)).one hd

theorem PairResidues.triple {c : Fin d → Fin k → V} {f : Fin d → Fin k → Q}
    (h : PairResidues c m x₀ U b e) (hE : E ⊆ U)
    (hf : ∀ x y z, f x z = f y z → c x z = c y z)
    {u : Fin 3 → Fin k} (hu : StrictMono u) (hh : EqualAt f E u) :
    Residues m x₀ E b e :=
  h E hE (u 0) (u 1) (hu (by decide)) fun x hx y hy =>
    ⟨hf x y _ (hh x hx y hy 0),hf x y _ (hh x hx y hy 1)⟩

#print axioms Residues.one
#print axioms PairResidues.fibers
#print axioms PairResidues.triple

end Incidence
