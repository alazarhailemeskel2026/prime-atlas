import MatrixLabelRounding

/-!
# Polynomial covers for the rounding data at a matrix scale

At a signed set of offsets |j| ≤ T, the common carries use two parameters.
With those fixed, each frequency needs only three more parameters to give
its error word. The quotient word for a matrix entry needs two parameters
once its error word is fixed. The bounds are independent of the resolution
and grid size. All estimates are deterministic.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

/-- Polynomial bound for the floors of k affine expressions with radius R
in r parameters. -/
def floorPrice (k R r : ℕ) : ℕ := (r + 1) * (2 * (k * (2 * R + 1)) + 1) ^ r

variable {α ι : Type*} [Fintype ι] {P : α → Prop} {J : ι → ℤ} {T : ℕ}

/-- A predicate on the full input can constrain the affine formulas to a
subfamily. The output only has to equal the stated floors on this subfamily. -/
theorem Cost.floor_formulas {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {v : α → ι → ℤ}
    (u : ι → V → ℝ) (hu : ∀ i, IsAffine (u i)) (x : α → V)
    (c : ι → ℤ) (R : ℕ)
    (he : ∀ a, P a → ∀ i, v a i = ⌊u i (x a)⌋)
    (hw : ∀ a, P a → ∀ i, |v a i - c i| ≤ (R : ℤ)) :
    Cost P v (floorPrice (Fintype.card ι) R (Module.finrank ℝ V)) := by
  have hc := Cost.floors (P := P) u hu x c R fun a ha i => by
    rw [← he a ha i]
    exact hw a ha i
  apply (hc.bound (regions_le _ _)).determines
  intro a ha b hb h
  funext i
  rw [he a ha i, he b hb i]
  exact congrFun h i

namespace Grid

variable (X : α → Grid) (U : α → ℝ)

theorem carry_cost (hJ : ∀ i, |J i| ≤ (T : ℤ)) :
    Cost P (fun x i => (X x).carry (J i)) (floorPrice (Fintype.card ι) (T + 1) 2) := by
  let u (i : ι) (z : ℝ × ℝ) := z.1 + (J i : ℝ) * z.2
  let x (b : α) := (Int.fract (X b).a,Int.fract (X b).d)
  have hu (i : ι) : IsAffine (u i) := by
    intro p q t
    simp [u]
    ring
  have h := Cost.floor_formulas (P := P) (v := fun b i => (X b).carry (J i))
    u hu x (fun _ => 0) (T + 1) (fun _ _ _ => rfl)
    (fun b _ i => by rw [sub_zero]; exact (X b).carry_bound _ (hJ i))
  simpa only [Module.finrank_prod, Module.finrank_self] using h

omit [Fintype ι] in
theorem parity_cost (p : ι → ℤ) (hc : ∀ b, P b → ∀ i, (X b).carry (J i) = p i) :
    Cost P (fun b i => (X b).parity (J i)) 4 := by
  have ha := Cost.modulo (P := P) (fun b => ⌊(X b).a⌋) (m := 2) (by decide)
  have hd := Cost.modulo (P := P) (fun b => ⌊(X b).d⌋) (m := 2) (by decide)
  apply (ha.pair hd).determines
  intro a ha' b hb' he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  change ⌊(X a).a⌋ % 2 = ⌊(X b).a⌋ % 2 at h₁
  change ⌊(X a).d⌋ % 2 = ⌊(X b).d⌋ % 2 at h₂
  funext i
  rw [parity_eq, parity_eq, hc a ha', hc b hb',h₁,h₂]

theorem error_cost (hJ : ∀ i, |J i| ≤ (T : ℤ)) (hu : ∀ b, P b → |U b| ≤ 1)
    (p : ι → ℤ) (hc : ∀ b, P b → ∀ i, (X b).carry (J i) = p i) :
    Cost P (fun b i => (X b).error (U b) (J i))
      (floorPrice (Fintype.card ι) (T + 2) 3) := by
  let u (i : ι) (z : ℝ × ℝ × ℝ) := z.1 + (J i : ℝ) * z.2.1 + (p i : ℝ) * z.2.2
  let x (b : α) := (Int.fract (U b * (X b).ticks 0),
    Int.fract (U b * (X b).d) - U b * Int.fract (X b).d, U b)
  have ha (i : ι) : IsAffine (u i) := by
    intro w z t
    simp [u]
    ring
  have he (b : α) (hb : P b) (i : ι) :
      (X b).error (U b) (J i) = ⌊u i (x b)⌋ := by
    rw [error, hc b hb i]
    unfold u x
    congr 1
    ring
  have h := Cost.floor_formulas (P := P) (v := fun b i => (X b).error (U b) (J i))
    u ha x (fun _ => 0) (T + 2) he
    (fun b hb i => by rw [sub_zero]; exact (X b).error_bound _ _ (hu b hb) (hJ i))
  simpa only [Module.finrank_prod, Module.finrank_self] using h

theorem wrap_cost {R : ℕ} (hR : 0 < R) (hJ : ∀ i, |J i| ≤ (T : ℤ))
    (hu : ∀ b, P b → |U b| ≤ 1) (e : ι → ℤ)
    (he : ∀ b, P b → ∀ i, (X b).error (U b) (J i) = e i) :
    Cost P (fun b i => (X b).wrap R (U b) (J i))
      (floorPrice (Fintype.card ι) (2*T + 3) 2) := by
  let u (i : ι) (z : ℝ × ℝ) := (z.1 + (J i : ℝ) * z.2 + (e i : ℝ)) / R
  let x (b : α) := (((X b).cell R (U b) 0 : ℝ), ((X b).slope R (U b) : ℝ))
  have ha (i : ι) : IsAffine (u i) := by
    intro w z t
    simp [u]
    ring
  have hw (b : α) (hb : P b) (i : ι) :
      (X b).wrap R (U b) (J i) = ⌊u i (x b)⌋ := by
    rw [wrap, he b hb i]
    have hcast :
        u i (x b) =
        (((X b).cell R (U b) 0 + J i * (X b).slope R (U b) + e i : ℤ) : ℝ) / R := by
      simp only [u,x,Int.cast_add,Int.cast_mul]
    rw [hcast, Int.floor_div_natCast, Int.floor_intCast]
  have h := Cost.floor_formulas (P := P) (v := fun b i => (X b).wrap R (U b) (J i))
    u ha x (fun _ => 0) (2*T + 3) hw
    (fun b hb i => by rw [sub_zero]; exact (X b).wrap_bound _ _ _ hR (hu b hb) (hJ i))
  simpa only [Module.finrank_prod, Module.finrank_self] using h

end Grid

#print axioms Grid.carry_cost
#print axioms Grid.error_cost
#print axioms Grid.wrap_cost
#print axioms Grid.parity_cost

end
end MatrixLabel
