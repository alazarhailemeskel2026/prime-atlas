import PilotTransferLaw
import Mathlib.Data.Finset.Prod

/-!
# Uniform cyclic origins in finite experiments

Extend a length-N profile periodically and average over its N possible
origins. The resulting finite pilot law is exactly stationary. For an
event depending on an interval of length s, the change from the original
mean over valid starts is bounded above by s/N. This estimate applies
separately to each progression and full-window test.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {N : ℕ} {θ : Params} {X : Pilot}

/-- Repeat the input on [0,N) with period N. -/
def wrap (N : ℕ) (P : Profile) : Profile := fun x => P (x % N)

private theorem mod_nonneg (hN : 0 < N) (x : ℤ) : 0 ≤ x % N :=
  Int.emod_nonneg x (Int.natCast_ne_zero.mpr hN.ne')

private theorem mod_lt (hN : 0 < N) (x : ℤ) : x % N < N :=
  Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hN)

/-- Independent uniform origin in a periodic copy of the interval. -/
def Pilot.cyclic (X : Pilot) (N : ℕ) (hN : 0 < N) : Pilot where
  Ω := X.Ω × ℕ
  support := X.support ×ˢ range N
  weight := fun u => X.weight u.1 / N
  profile := fun u => translate u.2 (wrap N (X.profile u.1))
  nonneg := fun u hu => div_nonneg (X.nonneg _ (mem_product.mp hu).1) (Nat.cast_nonneg _)
  total := by
    have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    rw [sum_product]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn, X.total]

theorem TwoValuedOn.cyclic (h : TwoValuedOn θ N X) (hN : 0 < N) :
    TwoValued θ (X.cyclic N hN) := by
  intro u hu x
  exact h u.1 (mem_product.mp hu).1 _ (mod_nonneg hN _) (mod_lt hN _)

theorem Pilot.cyclic_expect (X : Pilot) (hN : 0 < N) (f : Profile → ℝ) :
    (X.cyclic N hN).expect f =
      (∑ j ∈ range N, X.expect (fun P => f (translate j (wrap N P)))) / N := by
  change (∑ u ∈ X.support ×ˢ range N,
    X.weight u.1 / N * f (translate u.2 (wrap N (X.profile u.1)))) = _
  rw [sum_product, sum_comm, sum_div]
  apply sum_congr rfl
  intro j _
  unfold expect
  rw [sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem Pilot.cyclic_prob (X : Pilot) (hN : 0 < N) (E : Profile → Prop) :
    (X.cyclic N hN).prob E =
      (∑ j ∈ range N, X.prob (fun P => E (translate j (wrap N P)))) / N :=
  X.cyclic_expect hN (fun P => if E P then 1 else 0)

private def rotate (N : ℕ) (s : ℤ) (j : ℕ) : ℕ := ((j + s) % N).toNat

private theorem rotate_val (hN : 0 < N) (s : ℤ) (j : ℕ) :
    (rotate N s j : ℤ) = ((j : ℤ) + s) % N :=
  Int.toNat_of_nonneg (mod_nonneg hN _)

private theorem rotate_mem (hN : 0 < N) (s : ℤ) (j : ℕ) :
    rotate N s j ∈ range N := by
  apply mem_range.mpr
  have he := rotate_val hN s j
  have hl := mod_lt hN (j + s)
  omega

private theorem rotate_add (hN : 0 < N) (s x : ℤ) (j : ℕ) :
    ((rotate N s j : ℤ) + x) % N = ((j : ℤ) + s + x) % N := by
  rw [rotate_val hN, Int.emod_add_emod]

private theorem rotate_inverse (hN : 0 < N) (s : ℤ) (j : ℕ) (hj : j ∈ range N) :
    rotate N (-s) (rotate N s j) = j := by
  have he : (rotate N (-s) (rotate N s j) : ℤ) = j := by
    rw [rotate_val hN, rotate_add hN, add_neg_cancel_right]
    exact Int.emod_eq_of_lt (by omega) (by have := mem_range.mp hj; omega)
  exact_mod_cast he

/-- Rotation of the finite set of origins implements every translation,
including negative translations. -/
theorem Pilot.cyclic_stationary (X : Pilot) (hN : 0 < N) :
    (X.cyclic N hN).Stationary := by
  intro s f
  rw [cyclic_expect, cyclic_expect]
  congr 1
  refine sum_nbij' (rotate N s) (rotate N (-s)) (fun j _ => rotate_mem hN s j)
    (fun j _ => rotate_mem hN (-s) j) (rotate_inverse hN s) ?_ ?_
  · intro j hj
    simpa only [neg_neg] using rotate_inverse hN (-s) j hj
  · intro j _
    have he (P : Profile) : translate s (translate j (wrap N P)) =
        translate (rotate N s j) (wrap N P) := by
      funext x
      simp only [translate, wrap, rotate_add hN, add_assoc]
    simp only [he]

/-- Same local rule at all origins, reading only span consecutive sites. -/
def LocalTest (span : ℕ) (E : ℤ → Profile → Prop) : Prop :=
  ∀ (x y : ℤ) (P Q : Profile),
    (∀ i : ℕ, i < span → P (x + i) = Q (y + i)) → (E x P ↔ E y Q)

variable {span : ℕ} {E : ℤ → Profile → Prop}

theorem LocalTest.prob_shift (h : LocalTest span E) (hs : X.Stationary) (x : ℤ) :
    X.prob (E x) = X.prob (E 0) := by
  refine Eq.trans ?_ (hs.prob_translate x (E 0))
  apply Pilot.prob_congr
  intro ω _
  exact h x 0 _ _ (fun i _ => by simp [translate])

theorem LocalTest.valid_start (h : LocalTest span E) (X : Pilot) {j : ℕ}
    (hj : j + span ≤ N) :
    X.prob (fun P => E 0 (translate j (wrap N P))) = X.prob (E j) := by
  apply Pilot.prob_congr
  intro ω _
  apply h
  intro i hi
  simp only [translate, wrap, zero_add]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

private theorem crossing_count (N span : ℕ) :
    (∑ j ∈ range N, if ¬j + span ≤ N then (1 : ℝ) else 0) ≤ span := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  refine le_trans ?_ (card_range span).le
  apply card_le_card_of_injOn (fun j => N - 1 - j)
  · intro j hj
    obtain ⟨hj, hs⟩ := mem_filter.mp hj
    have := mem_range.mp hj
    exact mem_range.mpr (show N - 1 - j < span by omega)
  · intro i hi j hj he
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    change N - 1 - i = N - 1 - j at he
    omega

/-- The boundary error of a uniform cyclic origin is at most span/N.
No limiting process or independence between tests is used. -/
theorem LocalTest.cyclic_le (h : LocalTest span E) (X : Pilot) (hN : 0 < N) (x : ℤ) :
    (X.cyclic N hN).prob (E x) ≤ startMean X N span E + (span : ℝ) / N := by
  rw [h.prob_shift (X.cyclic_stationary hN) x, X.cyclic_prob hN, startMean, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl (crossing_count N span))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hj : j + span ≤ N
  · rw [if_pos hj, if_neg (not_not.mpr hj), add_zero, h.valid_start X hj]
  · rw [if_neg hj, if_pos hj, zero_add]
    exact X.prob_le_one _

theorem long_local (A : ℝ) (b : Bool) (d k : ℕ) :
    LocalTest (apSpan d k) (longFailure A b d k) := by
  intro x y P Q h
  have he : ap b d k x P = ap b d k y Q := by
    apply prod_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hu : j * d < apSpan d k :=
      Nat.lt_succ_of_le (Nat.mul_le_mul_right d (by omega : j ≤ k - 1))
    rw [h (j * d) hu]
  unfold longFailure
  rw [he]

theorem window_local (θ : Params) (b : Bool) (d k : ℕ) :
    LocalTest (windowSpan d k) (windowFailure θ b d k) := by
  intro x y P Q h
  have he : window b d k x P = window b d k y Q := by
    apply sum_congr rfl
    intro i hi
    apply prod_congr rfl
    intro j hj
    have hi' := mem_range.mp hi
    have hj' := Nat.mul_le_mul_right d (show j + 1 ≤ k from mem_range.mp hj)
    rw [Nat.succ_mul] at hj'
    have hl : i + j * d < windowSpan d k := by unfold windowSpan; omega
    have hh := h (i + j * d) hl
    rw [Int.natCast_add, ← add_assoc, ← add_assoc] at hh
    rw [hh]
  unfold windowFailure
  rw [he]

/-- Converting a scaled upper limit to a bound for all origins costs
two units of the corresponding constant. The eventual threshold is
allowed to depend on the entire fixed test. -/
theorem LocalTest.eventually_cyclic_le (h : LocalTest span E)
    {Y : ℕ → Pilot} {D C : ℝ} (hD : 0 ≤ D)
    (hlim : UpperLimit (fun N => D * startMean (Y N) N span E) C) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ hN : 0 < N, ∀ x : ℤ,
      D * ((Y N).cyclic N hN).prob (E x) ≤ C + 2 := by
  obtain ⟨M, hm⟩ := hlim 1 zero_lt_one
  obtain ⟨L, hl⟩ := exists_nat_ge (D * span)
  refine ⟨max M L, ?_⟩
  intro N hn hN x
  have h₁ := hm N (le_trans (le_max_left _ _) hn)
  have h₂ : D * ((span : ℝ) / N) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hN), one_mul]
    exact hl.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  refine (mul_le_mul_of_nonneg_left (h.cyclic_le (Y N) hN x) hD).trans ?_
  rw [mul_add]
  linarith

#print axioms Pilot.cyclic_stationary
#print axioms LocalTest.cyclic_le
#print axioms LocalTest.eventually_cyclic_le

end PilotTransfer
