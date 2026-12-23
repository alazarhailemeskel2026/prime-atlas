import PilotRegularLocal
import PilotTransferLaw

/-!
# Transferring the weak bound to finite stationary laws

The profiles are those of PilotTransfer. Each observable H defines an
integer orbit, and the uncentered maximal function is evaluated along it.
We prove the weak bound at the origin with the same constant 3 as on
the integer line. Boundary terms disappear by choosing a long enough
test interval after the witness radius is fixed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open PilotTransfer

/-- Evaluate an observable along the translation orbit. -/
def orbit (H : Profile → ℝ) (P : Profile) : ℤ → ℝ :=
  fun i => H (translate i P)

theorem shift_translate (P : Profile) (x z : ℤ) :
    translate z (translate x P) = translate (x + z) P := by
  funext y
  simp only [translate, add_assoc]

theorem average_translate (H : ℤ → ℝ) (x a b : ℤ) :
    average (fun z => H (x + z)) a b = average H (x+a) (x+b) := by
  have hc : (Icc a b).card = (Icc (x+a) (x+b)).card := by
    rw [Int.card_Icc, Int.card_Icc]
    omega
  have he : (∑ z ∈ Icc a b, H (x+z)) = ∑ z ∈ Icc (x+a) (x+b), H z := by
    refine sum_bij (fun i _ => x+i) ?_ ?_ ?_ ?_
    · intro i hi
      change x+i ∈ Icc (x+a) (x+b)
      rw [mem_Icc] at hi ⊢
      omega
    · intro i _ j _ hij
      exact add_left_cancel hij
    · intro z hz
      have hm : z-x ∈ Icc a b := by
        rw [mem_Icc] at hz ⊢
        omega
      exact ⟨z-x, hm, show x+(z-x) = z by omega⟩
    · intros
      rfl
  rw [average, average, hc, he]

theorem average_orbit (H : Profile → ℝ) (P : Profile) (x a b : ℤ) :
    average (orbit H (translate x P)) a b = average (orbit H P) (x+a) (x+b) := by
  rw [← average_translate]
  have hd : orbit H (translate x P) = fun z => orbit H P (x+z) := by
    funext z
    simp only [orbit, shift_translate]
  rw [hd]

theorem maximal_orbit (H : Profile → ℝ) (P : Profile) (x : ℤ) :
    maximal (orbit H (translate x P)) 0 = maximal (orbit H P) x := by
  unfold maximal
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨a, b, h, rfl⟩
    refine ⟨x+a, x+b, ?_, average_orbit _ _ _ _ _⟩
    simp only [mem_Icc] at *
    omega
  · rintro ⟨a, b, h, rfl⟩
    refine ⟨a-x, b-x, ?_, ?_⟩
    · simp only [mem_Icc] at *
      omega
    · rw [average_orbit, show x+(a-x)=a by omega, show x+(b-x)=b by omega]

variable {H : Profile → ℝ} {t : ℝ} {X : Pilot}

private def test (H : Profile → ℝ) (t : ℝ) (R : ℕ) (P : Profile) : Prop :=
  ∃ a b : ℤ, 0 ∈ Icc a b ∧ -(R : ℤ) ≤ a ∧ b ≤ (R : ℤ) ∧
    t < average (orbit H P) a b

private theorem test_count (hH : ∀ P, 0 ≤ H P) (ht : 0 < t)
    (P : Profile) (N R : ℕ) :
    t * (∑ i ∈ Icc (0:ℤ) N, if test H t R (translate i P) then (1:ℝ) else 0) ≤
      3 * ∑ i ∈ Icc (-(R:ℤ)) ((N:ℤ)+R), H (translate i P) := by
  let S := (Icc (0:ℤ) N).filter (fun i => test H t R (translate i P))
  let D := Icc (-(R:ℤ)) ((N:ℤ)+R)
  have hw : ∀ x ∈ S, ∃ a b : ℤ,
      x ∈ Icc a b ∧ Icc a b ⊆ D ∧ t < average (orbit H P) a b := by
    intro x hx
    obtain ⟨hx', a, b, h, ha, hb, hav⟩ := mem_filter.mp hx
    rw [average_orbit] at hav
    rw [mem_Icc] at hx' h
    exact ⟨x+a, x+b, mem_Icc.mpr ⟨by omega, by omega⟩,
      Icc_subset_Icc (by omega) (by omega), hav⟩
  have hs := weak_boxes (H := orbit H P) (fun _ => hH _) ht.le S D hw
  simpa only [S, D, orbit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using hs

private theorem mean_orbit (hs : X.Stationary) (H : Profile → ℝ) (S : Finset ℤ) :
    X.expect (fun P => ∑ i ∈ S, H (translate i P)) = S.card * X.expect H := by
  rw [Pilot.expect_sum]
  simp_rw [hs _ H]
  simp

private theorem test_cost (hs : X.Stationary) (hH : ∀ P, 0 ≤ H P) (ht : 0 < t)
    (N R : ℕ) :
    (N + 1 : ℝ) * (t * X.prob (test H t R)) ≤
      (N + 1 + 2*R : ℝ) * (3 * X.expect H) := by
  let f := fun P => if test H t R P then (1:ℝ) else 0
  let D := Icc (-(R:ℤ)) ((N:ℤ)+R)
  let S := Icc (0:ℤ) N
  have hS : (S.card : ℝ) = N + 1 := by
    have hc : S.card = N + 1 := by
      dsimp [S]
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc
  have hD : (D.card : ℝ) = N + 1 + 2*R := by
    have hc : D.card = N + 1 + 2*R := by
      dsimp [D]
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc
  have he : X.expect (fun P => t * ∑ i ∈ S, f (translate i P)) ≤
      X.expect (fun P => 3 * ∑ i ∈ D, H (translate i P)) :=
    Pilot.expect_mono fun _ _ => test_count hH ht _ _ _
  rw [Pilot.expect_const_mul, Pilot.expect_const_mul,
      mean_orbit hs f, mean_orbit hs H, hD, hS] at he
  change (N+1 : ℝ) * (t * X.expect f) ≤ _
  linarith

private theorem test_weak (hs : X.Stationary) (hH : ∀ P, 0 ≤ H P) (ht : 0 < t)
    (R : ℕ) : t * X.prob (test H t R) ≤ 3 * X.expect H := by
  by_contra! h
  have hd := sub_pos.mpr h
  obtain ⟨N, hN⟩ := exists_nat_gt
    (6 * R * X.expect H / (t * X.prob (test H t R) - 3 * X.expect H))
  have he := (div_lt_iff₀ hd).mp hN
  linarith [test_cost hs hH ht N R]

/-- In a finite pilot one radius covers the particular witness intervals
needed for all support points. No global bound on the step is required. -/
private theorem uniform_test (X : Pilot) (H : Profile → ℝ) (t : ℝ) :
    ∃ R : ℕ, ∀ ω ∈ X.support, t < maximal (orbit H (X.profile ω)) 0 →
      test H t R (X.profile ω) := by
  have one (ω : X.Ω) : ∃ r : ℕ, ∀ R : ℕ, r ≤ R →
      t < maximal (orbit H (X.profile ω)) 0 → test H t R (X.profile ω) := by
    by_cases h : t < maximal (orbit H (X.profile ω)) 0
    · obtain ⟨a, b, h0, hav⟩ := witness h
      exact ⟨a.natAbs + b.natAbs, fun R hR _ =>
        ⟨a, b, h0, by omega, by omega, hav⟩⟩
    · exact ⟨0, fun _ _ he => (h he).elim⟩
  let f := fun ω => Classical.choose (one ω)
  exact ⟨X.support.sup f, fun ω hω =>
    Classical.choose_spec (one ω) _ (le_sup (f := f) hω)⟩

/-- The stationary weak inequality for the uncentered maximal function. -/
theorem stationary_weak (hs : X.Stationary) (hH : ∀ P, 0 ≤ H P) (ht : 0 < t) :
    t * X.prob (fun P => t < maximal (orbit H P) 0) ≤ 3 * X.expect H := by
  obtain ⟨R, h⟩ := uniform_test X H t
  exact (mul_le_mul_of_nonneg_left (Pilot.prob_mono h) ht.le).trans (test_weak hs hH ht R)

/-- A first-moment bound for the square root of the maximal observable. -/
theorem stationary_sqrt (hs : X.Stationary) (hH : ∀ P, 0 ≤ H P) :
    X.expect (fun P => Real.sqrt (maximal (orbit H P) 0)) ≤
      2 * Real.sqrt (3 * X.expect H) := by
  have h := layers X.support X.weight (fun ω => maximal (orbit H (X.profile ω)) 0)
    (A := 3 * X.expect H) (mul_nonneg (by norm_num) (Pilot.expect_nonneg fun _ _ => hH _))
    X.nonneg (fun _ _ => maximal_nonneg (fun _ => hH _) _) (by
      intro a ha
      have hwk := stationary_weak hs hH ha
      simpa only [Pilot.prob, Pilot.expect, mul_ite, mul_one, mul_zero, sum_filter] using hwk)
  rw [X.total, Real.sqrt_one, mul_one] at h
  exact h

#print axioms maximal_orbit
#print axioms stationary_weak
#print axioms stationary_sqrt
end PilotRegular
