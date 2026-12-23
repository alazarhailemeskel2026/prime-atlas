import IncidenceCubic
import RealizedLabelsGeometry

/-!
# Observations on the realized upper and potential classes

It suffices to check the matrix pair estimate at the single higher
cutoff m^0.9 for both collisions. On a later triple the matrix
observations come from the first two labels and the cubic projections
come from all three labels. All positions use the same origin and step.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace Incidence
open GeoLabel RealizedLabels Erdos1183.CubicLabel Erdos1183.CubicLabel.Supply
variable {σ γ V Q A : Type} [Fintype σ] {m d k x₀ N : ℕ} {a C L b e : ℝ}
    {U : Finset (Fin d)} {W : WindowMoment.Schedule V Q d k}
    {S : GeoLabel.Schedule} {T : Table σ γ} {F : Aux (Slow S T)}

/-- A pair of prescribed matrix sites at the high cutoff. -/
def MatrixPairs (T : Table σ γ) (m x₀ k : ℕ) (U : Finset (Fin d)) (b e : ℝ) : Prop :=
  ∀ E ⊆ U, ∀ i j : Fin k, i < j →
    (∀ x ∈ E, ∀ y ∈ E, ∀ l ≥ T.first, threshold m ≤ ((l^4:ℕ):ℝ) →
      T.value (start x₀ x) d i.val l = T.value (start x₀ y) d i.val l ∧
      T.value (start x₀ x) d j.val l = T.value (start x₀ y) d j.val l) →
    Residues m x₀ E b e

theorem MatrixPairs.project {c : Fin d → Fin k → V}
    (h : MatrixPairs T m x₀ k U b e)
    (hc : ∀ x y i, c x i = c y i → ∀ l ≥ T.first, threshold m ≤ ((l^4:ℕ):ℝ) →
      T.value (position x₀ x i) 0 0 l = T.value (position x₀ y i) 0 0 l) :
    PairResidues c m x₀ U b e := by
  intro E hE i j hij he
  apply h E hE i j hij
  intro x hx y hy l hl hu
  obtain ⟨hi,hj⟩ := he x hx y hy
  have hi' := hc x y i hi l hl hu
  have hj' := hc x y j hj l hl hu
  simp only [position,value_at] at hi' hj'
  exact ⟨hi',hj'⟩

namespace Boxes
variable (B : Boxes W A)
theorem realized
    (h : Matches S T F modulus (fun j => mesh (modulus j)) N x₀ m L W)
    (hm : 1 ≤ (m:ℝ)) (hcut : W.i₀ = Incidence.cutoff m)
    (hc : (B.all.card:ℝ) ≤ (2:ℝ)^(C*(m:ℝ)^(9/10:ℝ)))
    (hf : W.main → SentinelGrid.FrequentBound W.regular W.upper m W.H)
    (hp : ∀ u ∈ B.all, MatrixPairs T m x₀ k (B.cell u) (B.bits u)
      (C*(m:ℝ)^(9/10:ℝ))) :
    B.Observations m x₀ C := by
  refine ⟨hc,hf,?_,?_,?_⟩
  · exact fun u hu => (hp u hu).project (fun _ _ _ he => h.sentinel_matrix he)
  · have hl : lowCut m ≤ threshold m :=
      rpow_le_rpow_of_exponent_le hm (by norm_num : (8/10:ℝ) ≤ 9/10)
    exact fun u hu => (hp u hu).project (fun _ _ _ he l h₁ h₂ =>
      h.potential_matrix he l h₁ (hl.trans h₂))
  · intro i hi _ x y z he
    rw [hcut] at hi
    exact h.stage_slots_of_large hi he

theorem realized_cost
    (h : Matches S T F modulus (fun j => mesh (modulus j)) N x₀ m L W)
    (s : Incidence.Scale a C m) (hC : 0 ≤ C) (hd : 0 < d)
    (v : Values W a C m (extension d)) (hi : W.i₁ = horizon m)
    (hc : (B.all.card:ℝ) ≤ (2:ℝ)^(C*(m:ℝ)^(9/10:ℝ)))
    (hf : W.main → SentinelGrid.FrequentBound W.regular W.upper m W.H)
    (hp : ∀ u ∈ B.all, MatrixPairs T m x₀ k (B.cell u) (B.bits u)
      (C*(m:ℝ)^(9/10:ℝ)))
    {Z : WindowMoment.Draw (m^2) (Fin d) → Fin (m^2) → ℝ}
    (hZ : ∀ p i, W.Price p i (Z p i)) :
    WindowMoment.CostBound Z (4 * W.ρ⁻¹ + 1) :=
  (B.realized h s.one v.boundary hc hf hp).cost s hC hd v hi h.geometry hZ

#print axioms MatrixPairs.project
#print axioms realized
#print axioms realized_cost

end Boxes
end Incidence
