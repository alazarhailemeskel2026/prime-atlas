import GJModel
import Mathlib.LinearAlgebra.Dual.Lemmas

open Finset Module
namespace GJ
noncomputable section

variable {n k : ℕ}

/-- Coordinate restrictions span the whole dual of a real subspace, so they
contain a basis. The selected coordinates may be prescribed arbitrarily. -/
theorem coordinate_system (V : Submodule ℝ (Fin n → ℝ)) (hk : finrank ℝ V = k) :
    ∃ (σ : Fin k → Fin n) (a : Fin n → Fin k → ℝ), Function.Injective σ ∧
      (∀ y : V, ∀ i, ∑ j, a i j * y.val (σ j) = y.val i) ∧
      (∀ z : Fin k → ℝ, ∃ y : V, ∀ j, y.val (σ j) = z j) := by
  classical
  let p : Fin n → V →ₗ[ℝ] ℝ := fun i => (LinearMap.proj i).comp V.subtype
  have full : Submodule.span ℝ (Set.range p) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show y.val ≠ 0 from fun h => hy (Subtype.ext h))
    exact ⟨p i, ⟨i, rfl⟩, hi⟩
  obtain ⟨ι, u, hu, hs, hl⟩ := exists_linearIndependent' ℝ p
  letI := Fintype.ofInjective u hu
  rw [full] at hs
  have hcard : Fintype.card ι = k := by
    have he : finrank ℝ (Dual ℝ V) = Fintype.card ι :=
      Module.finrank_eq_card_basis (Basis.mk hl hs.ge)
    rw [Subspace.dual_finrank_eq, hk] at he
    exact he.symm
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let σ := u ∘ e
  have span : Submodule.span ℝ (Set.range (p ∘ σ)) = ⊤ := by
    change Submodule.span ℝ (Set.range ((p ∘ u) ∘ e)) = ⊤
    rw [e.surjective.range_comp, hs]
  have coefs (i : Fin n) : ∃ c : Fin k → ℝ, ∑ j, c j • (p ∘ σ) j = p i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    rw [span]
    exact Submodule.mem_top
  choose a ha using coefs
  have recon (y : V) (i : Fin n) : ∑ j, a i j * y.val (σ j) = y.val i := by
    have h := LinearMap.congr_fun (ha i) y
    rw [LinearMap.sum_apply] at h
    exact h
  let T : V →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi (p ∘ σ)
  have hinj : Function.Injective T := by
    intro y z h
    apply Subtype.ext
    funext i
    rw [← recon y i, ← recon z i]
    exact Finset.sum_congr rfl fun j _ => congrArg (a i j * ·) (congrFun h j)
  have onto : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_pi, Fintype.card_fin, hk])).mp hinj
  refine ⟨σ, a, hu.comp e.injective, recon, ?_⟩
  intro z
  obtain ⟨y, hy⟩ := onto z
  exact ⟨y, fun j => congrFun hy j⟩

/-- Embed a Boolean vector in the standard real cube. -/
def cubePoint (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then 1 else 0

theorem cubePoint_injective : Function.Injective (cubePoint (n := n)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  unfold cubePoint at hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

/-- Boolean intersection of the translated subspace w + V. -/
def affineIntersection (V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ) :
    Finset (Fin n → Bool) := by
  classical
  exact univ.filter fun x => cubePoint x - w ∈ V

@[simp] theorem mem_affineIntersection (V : Submodule ℝ (Fin n → ℝ))
    (w : Fin n → ℝ) (x : Fin n → Bool) :
    x ∈ affineIntersection V w ↔ cubePoint x - w ∈ V := by
  classical
  simp [affineIntersection]

/-- Boolean intersection of the linear subspace V. -/
def intersection (V : Submodule ℝ (Fin n → ℝ)) : Finset (Fin n → Bool) := by
  classical
  exact univ.filter fun x => cubePoint x ∈ V

@[simp] theorem mem_intersection (V : Submodule ℝ (Fin n → ℝ)) (x : Fin n → Bool) :
    x ∈ intersection V ↔ cubePoint x ∈ V := by
  classical
  simp [intersection]

theorem value_cubePoint (a : Fin k → ℝ) (x : Fin k → Bool) :
    value a x = ∑ j, a j * cubePoint x j := by
  unfold value
  apply Finset.sum_congr rfl
  intro j _
  cases hj : x j <;> simp [cubePoint, hj]

/-- One family of coefficient rows works uniformly for all translates.
Only the constant terms change. -/
theorem affine_coordinates (V : Submodule ℝ (Fin n → ℝ)) (hk : finrank ℝ V = k) :
    ∃ (σ : Fin k → Fin n) (a : Fin n → Fin k → ℝ), Function.Injective σ ∧
      ∀ w : Fin n → ℝ, (affineIntersection V w).card =
        (hits a (fun i => w i - ∑ j, a i j * w (σ j))).card := by
  classical
  obtain ⟨σ, a, hσ, recon, onto⟩ := coordinate_system V hk
  refine ⟨σ, a, hσ, ?_⟩
  intro w
  let b : Fin n → ℝ := fun i => w i - ∑ j, a i j * w (σ j)
  have eqn (y : Fin n → ℝ) (hy : y - w ∈ V)
      (x : Fin k → Bool) (hx : ∀ j, y (σ j) = cubePoint x j) (i : Fin n) :
      b i + value (a i) x = y i := by
    have h := recon ⟨y - w, hy⟩ i
    simp only [Pi.sub_apply, hx, mul_sub, Finset.sum_sub_distrib] at h
    unfold b
    rw [value_cubePoint]
    linarith
  apply Finset.card_bij (fun x _ => x ∘ σ)
  · intro x hx
    apply (mem_hits _ _ _).mpr
    intro i
    rw [eqn (cubePoint x) (by simpa using hx) (x ∘ σ) (fun _ => rfl) i]
    simp [cubePoint]
  · intro x hx x' hx' he
    apply cubePoint_injective
    funext i
    rw [← eqn (cubePoint x) (by simpa using hx) (x ∘ σ) (fun _ => rfl) i,
        ← eqn (cubePoint x') (by simpa using hx') (x' ∘ σ) (fun _ => rfl) i, he]
  · intro x hx
    obtain ⟨z, hz⟩ := onto (fun j => cubePoint x j - w (σ j))
    let y := z.val + w
    have hy : y - w ∈ V := by simp [y]
    have hyx (j : Fin k) : y (σ j) = cubePoint x j := by
      simp [y, hz]
    let u : Fin n → Bool := fun i => decide (y i = 1)
    have hu : cubePoint u = y := by
      funext i
      have hi := (mem_hits _ _ _).mp hx i
      rw [eqn y hy x hyx i] at hi
      rcases hi with hi | hi <;> simp [cubePoint, u, hi]
    refine ⟨u, (mem_affineIntersection _ _ _).mpr (by rw [hu]; exact hy), ?_⟩
    apply cubePoint_injective
    funext j
    exact (congrFun hu (σ j)).trans (hyx j)

/-- A translate gives the Boolean feasibility problem for affine forms. -/
theorem affine_projection (V : Submodule ℝ (Fin n → ℝ)) (hk : finrank ℝ V = k)
    (w : Fin n → ℝ) :
    ∃ (a : Fin n → Fin k → ℝ) (b : Fin n → ℝ),
      (affineIntersection V w).card = (hits a b).card := by
  obtain ⟨σ, a, _, h⟩ := affine_coordinates V hk
  exact ⟨a, _, h w⟩

/-- The original linear-subspace problem is the zero-shift case. -/
theorem projection (V : Submodule ℝ (Fin n → ℝ)) (hk : finrank ℝ V = k) :
    ∃ a : Fin n → Fin k → ℝ, (intersection V).card = (hits a 0).card := by
  obtain ⟨σ, a, _, h⟩ := affine_coordinates V hk
  have h0 : affineIntersection V 0 = intersection V := by
    ext x
    simp
  refine ⟨a, ?_⟩
  rw [← h0]
  simpa [Pi.zero_def] using h 0

#print axioms projection
#print axioms affine_projection
end
end GJ
