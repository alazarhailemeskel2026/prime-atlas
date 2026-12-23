import IncidenceResidues
import IncidenceFrequency
import IncidenceMargins
import CubicLabelWindow
import CubicLabelRates

/-!
# Matrix and cubic inputs for the ordered-list cost

Three prescribed observations at a late stage force the three cubic
pairs for every modulus through that stage, and the zero-stage matrix
observations at two of the three positions. Their joint frequency is
bounded with the same class exponent as for pairs. The explicit
modulus schedule supplies the terminal mass and the late savings.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace Incidence
open Erdos1183.CubicLabel Erdos1183.CubicLabel.Supply WindowMoment
variable {V Q A : Type} {m d k x₀ j : ℕ} {a C b e : ℝ}
    {U : Finset (Fin d)} {S : Schedule V Q d k}

/-- Logarithmic cost of the prefix extensions at the fixed step d. -/
def extension (d j : ℕ) : ℝ :=
  ∑ l ∈ Icc 1 j, logWeight (modulus l) (level (modulus l) d)

/-- The three-site exponent, with the same fixed step and divisors. -/
def mass (d j : ℕ) : ℝ :=
  ∑ l ∈ Icc 1 j, logMass (modulus l) (level (modulus l) d)

theorem cubic_savings (s : Scale a C m) (d : ℕ) :
    Savings m (horizon m) (extension d) (mass d) := by
  have hp : 0 < m := by have := s.large; omega
  have ha (l : ℕ) : level (modulus l) d ∈ (modulus l).divisors :=
    divisor_level (modulus_valid l) d
  refine ⟨(horizon_size hp).2.1,(horizon_size hp).2.2,?_,?_⟩
  · exact (horizon_estimates hp s.logLarge (fun l => level (modulus l) d)
      (fun l _ => ha l)).2.2.le
  · intro i hi _
    exact cumulative_rate (a := fun l => level (modulus l) d) hi (fun l _ => ha l)

/-- A late position label determines all its cubic observations. -/
def Projects (f : Fin d → Fin k → Q) (x₀ j : ℕ) : Prop :=
  ∀ x y z, f x z = f y z → ∀ l ∈ Icc 1 j,
    pair (modulus l) (mesh (modulus l)) (start x₀ x + z.val*d) =
    pair (modulus l) (mesh (modulus l)) (start x₀ y + z.val*d)

theorem cubic_fibers {c : Fin d → Fin k → V} {f : Fin d → Fin k → Q}
    (hm : 2 ≤ m) (hd : 0 < d) (hk : k ≤ m^2) (hj : j ≤ horizon m)
    (h : PairResidues c m x₀ U b e)
    (hf : ∀ x y z, f x z = f y z → c x z = c y z)
    (hp : Projects f x₀ j) :
    Fibers 3 f U (d * (2:ℝ)^(-b - mass d j + e + 55*(logb 2 m)^2)) := by
  intro E hE u hu hh
  apply card_of_mass hd
  have h01 : (u 0).val < (u 1).val := hu (by decide)
  have h12 : (u 1).val < (u 2).val := hu (by decide)
  refine three_window hm hj hd h01 h12 (u 2).isLt hk E (start x₀) (fun _ => (d:ℝ)⁻¹)
    ?_ b e (h.triple hE hf hu hh)
  intro l hl x hx y hy z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact hp x y _ (hh x hx y hy 0) l hl
  · exact hp x y _ (hh x hx y hy 1) l hl
  · exact hp x y _ (hh x hx y hy 2) l hl

namespace Boxes
variable (B : Boxes S A)

/-- Remaining inputs from the matrix experiment, the sentinel grid
and the concrete realization of the stage labels. -/
structure Observations (m x₀ : ℕ) (C : ℝ) : Prop where
  classes : (B.all.card:ℝ) ≤ (2:ℝ)^(C*(m:ℝ)^(9/10:ℝ))
  high : S.main → SentinelGrid.FrequentBound S.regular S.upper m S.H
  upper : ∀ u ∈ B.all, PairResidues S.upper m x₀ (B.cell u) (B.bits u)
    (C*(m:ℝ)^(9/10:ℝ))
  zero : ∀ u ∈ B.all, PairResidues (S.label 0) m x₀ (B.cell u) (B.bits u)
    (C*(m:ℝ)^(9/10:ℝ))
  late : ∀ i, S.i₀ < i → i ≤ S.i₁ → Projects (S.label i) x₀ i


variable {B}

theorem Observations.inputs (o : B.Observations m x₀ C)
    (hm : 2 ≤ m) (hd : 0 < d) (hk : k ≤ m^2)
    (hi : S.i₁ = horizon m) (hg : S.Geometry) :
    B.Inputs m C (mass d) := by
  refine ⟨o.high,fun u hu => (o.upper u hu).fibers hd,
    fun u hu => (o.zero u hu).fibers hd,?_⟩
  intro u hu j hj hj'
  refine cubic_fibers hm hd hk (hj'.trans_eq hi) (o.zero u hu) ?_ (o.late j hj hj')
  intro x y z he
  exact hg.refines _ _ (Nat.zero_le j) x y z z he

/-- No input in this theorem depends on a previous draw list. The
conclusion is a uniform fresh-start price bound for every prefix. -/
theorem Observations.cost (o : B.Observations m x₀ C) (s : Scale a C m) (hC : 0 ≤ C)
    (hd : 0 < d) (v : Values S a C m (extension d))
    (hi : S.i₁ = horizon m) (hg : S.Geometry)
    {W : Draw (m^2) (Fin d) → Fin (m^2) → ℝ} (hW : ∀ p i, S.Price p i (W p i)) :
    CostBound W (4 * S.ρ⁻¹ + 1) := by
  have g : Savings m S.i₁ (extension d) (mass d) := by
    rw [hi]
    exact cubic_savings s d
  exact (o.inputs s.large hd v.short hi hg).cost s hC v.short g.upper o.classes
    (v.slack s hC g) hW

#print axioms cubic_savings
#print axioms cubic_fibers
#print axioms Observations.inputs
#print axioms Observations.cost
end Boxes
end Incidence
