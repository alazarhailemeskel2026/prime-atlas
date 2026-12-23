import IncidenceBudget
import IncidenceMatrix
import IncidenceResidues
import MarkerRealCodes
import MatrixLabelScaleSums

/-!
# The matrix classes through a concrete window

The index set is the image of the actual window, without assuming that
different starts or identical classes have the same regularity. Its
cardinality follows from finite fourth-power labels. The lower bound
on the information cost uses only primes at exponents at most m, so
neither the shift nor the length multiplier affects the estimate.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace Incidence
open MarkerReal
variable {σ γ V Q : Type} [Fintype σ] {T : GeoLabel.Table σ γ}
    {m d k x₀ : ℕ} {a C c : ℝ} {p : ForcedWord.Config}
    {W : WindowMoment.Schedule V Q d k}

/-- Constant in the lower matrix-class information bound. -/
def deficit (c : ℝ) (first s : ℕ) :=
  4*c + 2*(4*c*(first:ℝ)^3+s)

theorem class_lower (h : MatrixLabel.PrimeInterval T.first (Fintype.card σ) c
      (fun j => (T.scale j).Q))
    (hs : 0 < Fintype.card σ) (hc : 0 ≤ c) (hm : 1 ≤ (m:ℝ)) (f : Code) :
    c*m - deficit c T.first (Fintype.card σ) * (m:ℝ)^(3/4:ℝ) ≤ B T p m f := by
  have hj : ∀ j, j ∈ T.early m ↔ T.first ≤ j ∧ (j:ℝ)^4 ≤ m := by
    intro j
    rw [T.early_iff]
    exact_mod_cast (Iff.rfl : T.first ≤ j ∧ j^4 ≤ m ↔ T.first ≤ j ∧ j^4 ≤ m)
  have hf : T.early m ⊆ T.early (p.U m) := by
    intro j he
    have hx := T.early_iff.mp he
    exact T.early_iff.mpr ⟨hx.1,hx.2.trans (by unfold ForcedWord.Config.U ForcedWord.edge; omega)⟩
  rw [B_eq]
  refine ((h.profile hs hc).sum_ge hm hj).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hf (fun j _ _ =>
    Charge.Q_nonneg (Fintype.card σ) (T.scale j))).trans ?_
  apply sum_le_sum
  intro j _
  exact le_add_of_nonneg_right <| by
    split
    · exact Charge.F_nonneg _ _
    · exact le_rfl

/-- The actual numerical class and omission set associated with x.
All starts use the same matrix sample and offset bound. -/
def classAt (T : GeoLabel.Table σ γ) (p : ForcedWord.Config)
    (m k x₀ : ℕ) (x : Fin d) : Code :=
  code T p m k (start x₀ x) d

omit [Fintype σ] in
theorem classAt_eq (T : GeoLabel.Table σ γ) (p : ForcedWord.Config)
    (m k x₀ : ℕ) (x : Fin d) :
    classAt T p m k x₀ x = code T p m k (x₀+x.val) d := rfl

omit [Fintype σ] in
theorem early_bound (T : GeoLabel.Table σ γ) (hU : p.U m ≤ 2*m) :
    ((T.early (p.U m)).card:ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ) := by
  simpa only [Fintype.card_coe] using T.early_card hU

theorem Scale.few (s : Scale a C m) (hc : 0 ≤ C) :
    2*(m:ℝ)^(0.25:ℝ) < a*m := by
  have h₀ := s.pos
  have h₁ := s.power_small (by norm_num : (0.25:ℝ) ≤ 985/1000)
  refine lt_of_lt_of_le ?_ s.pilot
  unfold total
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

def omittedAt (T : GeoLabel.Table σ γ) (p : ForcedWord.Config)
    (m k : ℕ) (f : Code) : Finset (Fin k) :=
  univ.filter (fun i => ∃ j ∈ T.early (p.U m), f j = some (some i.val))

structure Uses (W : WindowMoment.Schedule V Q d k) (T : GeoLabel.Table σ γ)
    (p : ForcedWord.Config) (m x₀ : ℕ) : Prop where
  bits : ∀ x, W.regular x → W.B x = B T p m (classAt T p m k x₀ x)
  omitted_subset : W.main → ∀ x, W.regular x →
    W.omitted x ⊆ omittedAt T p m k (classAt T p m k x₀ x)

namespace Uses

def classes (u : Uses W T p m x₀) : Boxes W Code where
  all := univ.image (classAt T p m k x₀ (d := d))
  which := classAt T p m k x₀
  bits := B T p m
  covers x _ := mem_image_of_mem _ (mem_univ x)
  price := u.bits

variable (u : Uses W T p m x₀)
include u

theorem num :
    u.classes.all.card ≤ (k+2)^(T.early (p.U m)).card :=
  (encode_cost T (p.h m) (p.U m) k (fun _ : Fin d => True)
    (start x₀) (fun _ => d)).card_image univ (fun _ _ => trivial)

theorem count (s : Scale a C m) (hC : 6 ≤ C) (hU : p.U m ≤ 2*m)
    (hk : k ≤ m^2) :
    (u.classes.all.card:ℝ) ≤ (2:ℝ)^(C*(m:ℝ)^(9/10:ℝ)) := by
  have hu := early_bound T hU
  rw [show (0.25:ℝ) = 1/4 by norm_num] at hu
  exact s.class_count (by linarith) (by linarith : 3*(2:ℝ) ≤ C) hk hu u.num

theorem omissions (s : Scale a C m) (hC : 2 ≤ C) (hU : p.U m ≤ 2*m)
    (hmain : W.main) (x : Fin d) (hx : W.regular x) :
    ((W.omitted x).card:ℝ) ≤ C*(m:ℝ)^(985/1000:ℝ) := by
  have hu := early_bound T hU
  rw [show (0.25:ℝ) = 1/4 by norm_num] at hu
  apply s.omissions (by linarith) hC hu (p := classAt T p m k x₀ x)
  exact fun i hi => (mem_filter.mp (u.omitted_subset hmain x hx hi)).2

theorem minBits (s : Scale a C m) (hC : 0 ≤ C)
    (h : MatrixLabel.PrimeInterval T.first (Fintype.card σ) c (fun j => (T.scale j).Q))
    (hs : 0 < Fintype.card σ) (h₀ : 0 ≤ c) (hc : 3*a ≤ c)
    (hK : deficit c T.first (Fintype.card σ) ≤ C)
    (x : Fin d) (hx : W.regular x) : 2*a*m ≤ W.B x := by
  rw [u.bits x hx]
  exact s.exponent_lb hC hc hK (class_lower h hs h₀ s.one _)

theorem cell_agrees {f : Code} {x : Fin d} (hx : x ∈ u.classes.cell f)
    {j : ℕ} (hj : j ∈ T.early (p.U m)) :
    f j = forgetFin (rawFlag T (p.h m) k (start x₀ x) d j) := by
  rw [← (u.classes.mem_cell.mp hx).2]
  exact encode_at T hj

end Uses

/-- The optional upper endpoint in Main is automatic for the
remaining range of lengths. -/
theorem main_range (p : ForcedWord.Config) {m k : ℕ}
    (hk : k < 2*p.t m) : p.Main m k ↔ p.lower*m ≤ k := by
  have hh : (k:ℝ) < 2*(p.t m:ℝ) := by exact_mod_cast hk
  exact and_iff_left (by linarith [p.t_le m] : (k:ℝ) ≤ 2*p.α*m)

theorem length (p : ForcedWord.Config) {m k : ℕ} (hα : p.α ≤ 1/4000)
    (hk : k < 2*p.t m) : (k:ℝ) ≤ (m:ℝ)/2000 := by
  have hh : (k:ℝ) < 2*(p.t m:ℝ) := by exact_mod_cast hk
  linarith [p.t_le m,mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg m)]

#print axioms class_lower
#print axioms classAt_eq
#print axioms early_bound
#print axioms Scale.few
#print axioms Uses.count
#print axioms Uses.omissions
#print axioms Uses.minBits
#print axioms Uses.cell_agrees
#print axioms main_range
#print axioms length
end Incidence
