import PilotTransferDefects

/-!
# Uniform probability bounds for finite defects

Each fixed exponent uses just one long-test constant and one
window-test constant. Summing the progression lengths geometrically
costs a factor two. Short lengths contribute at most 52B choices.
There are at most 5B^100 origins and 2B^50 steps. All bounds are
uniform in the radius of the available box.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {X : Pilot}

theorem Pilot.prob_exists_finset {α : Type} (X : Pilot) (D : Finset α)
    (E : α → Profile → Prop) :
    X.prob (fun P => ∃ i ∈ D, E i P) ≤ ∑ i ∈ D, X.prob (E i) := by
  let F := fun i P => if E i P then (1 : ℝ) else 0
  change _ ≤ ∑ i ∈ D, X.expect (F i)
  rw [← Pilot.expect_sum]
  apply Pilot.expect_mono
  intro ω _
  have hn : ∀ i ∈ D, 0 ≤ F i (X.profile ω) := by
    intro i _
    unfold F
    split <;> norm_num
  by_cases he : ∃ i ∈ D, E i (X.profile ω)
  · simp only [if_pos he]
    obtain ⟨i, hi, hw⟩ := he
    simpa only [F, if_pos hw] using single_le_sum hn hi
  · simp only [if_neg he]
    exact sum_nonneg hn

theorem Pilot.prob_or (X : Pilot) (E F : Profile → Prop) :
    X.prob (fun P => E P ∨ F P) ≤ X.prob E + X.prob F := by
  unfold Pilot.prob
  rw [← Pilot.expect_add]
  apply Pilot.expect_mono
  intro ω _
  by_cases he : E (X.profile ω) <;> by_cases hf : F (X.profile ω) <;> norm_num [he, hf]

namespace DefectSystem

variable {S : DefectSystem} {j i m a r d k : ℕ} {x : ℤ}

/-- Truncating a geometric sum at any finite set of exponents. -/
theorem geometric (J : Finset ℕ) : ∑ i ∈ J, ((2 : ℝ) ^ i)⁻¹ ≤ 2 := by
  have aux (n : ℕ) : ∑ i ∈ range n, ((2 : ℝ) ^ i)⁻¹ = 2 - 2 * ((2 : ℝ) ^ n)⁻¹ := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, mul_inv_rev]
      ring
  obtain ⟨n, hn⟩ := exists_nat_subset_range J
  refine (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => by positivity)).trans ?_
  rw [aux]
  exact sub_le_self _ (by positivity)

/-- Trade an extra power in a probability estimate for a summable factor. -/
theorem trade_power {p C : ℝ} {q h u : ℕ} (hp : 0 ≤ p)
    (he : q + h ≤ u) (hb : (2 : ℝ) ^ u * p ≤ C) :
    (2 : ℝ) ^ q * p ≤ C * ((2 : ℝ) ^ h)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = (2 : ℝ) ^ (q + h) * p := by rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ u * p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) hp
    _ ≤ C := hb

theorem long_tail (hs : X.Stationary) (ht : S.Law X)
    (ha : (m : ℝ) ≤ a * S.ε) (hk : k ∈ S.longSet j d) (x : ℤ) :
    (2 : ℝ) ^ (m * j) * X.prob (longFailure S.A S.b d k x) ≤
      S.θ.longConst (2 * a + 1) * ((2 : ℝ) ^ k)⁻¹ := by
  obtain ⟨hl, hc, hsp⟩ := mem_longSet.mp hk
  have hi : m * j + k ≤ (2 * a + 1) * k := by
    have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg j)
    have h₂ := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 * a by positivity)
    exact_mod_cast (show (m : ℝ) * j + k ≤ (2 * a + 1) * k by linarith only [h₁, h₂])
  apply trade_power (X.prob_nonneg _) hi
  have h := long_local S.A S.b d k
  rw [h.prob_shift hs x, ← h.prob_shift hs (-(S.R : ℤ))]
  exact ht.long _ d k hl (by unfold Fits; omega) _ (Nat.succ_pos _)

theorem short_tail (hs : X.Stationary) (ht : S.Law X)
    (hm : 0 < m) (hk : k ∈ S.shortSet j d) (x : ℤ) :
    (2 : ℝ) ^ (m * j) * X.prob (windowFailure S.θ S.b d k x) ≤
      S.θ.windowConst (10 * m) := by
  obtain ⟨hshort, hd, hsp⟩ := mem_shortSet.mp hk
  have hpow : (2 : ℝ) ^ (m * j) ≤ (d : ℝ) ^ (10 * m) := by
    rw [Nat.mul_comm m j, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
  apply le_trans (mul_le_mul_of_nonneg_right hpow (X.prob_nonneg _))
  have h := window_local S.θ S.b d k
  rw [h.prob_shift hs x, ← h.prob_shift hs (-(S.R : ℤ))]
  exact ht.short _ d k hshort (by unfold Fits; omega) _ (Nat.mul_pos (by decide) hm)

theorem weighted_union {α : Type} {a : ℝ} (ha : 0 ≤ a) (D : Finset α)
    (E : α → Profile → Prop) (f : α → ℝ) (h : ∀ i ∈ D, a * X.prob (E i) ≤ f i) :
    a * X.prob (fun P => ∃ i ∈ D, E i P) ≤ ∑ i ∈ D, f i := by
  apply le_trans (mul_le_mul_of_nonneg_left (X.prob_exists_finset D E) ha)
  rw [mul_sum]
  exact sum_le_sum h

private theorem weighted_const {α : Type} {a c : ℝ} (ha : 0 ≤ a) (D : Finset α)
    (E : α → Profile → Prop) (h : ∀ i ∈ D, a * X.prob (E i) ≤ c) :
    a * X.prob (fun P => ∃ i ∈ D, E i P) ≤ D.card * c := by
  simpa only [sum_const, nsmul_eq_mul] using weighted_union ha D E (fun _ => c) h

/-- The exponent of the long-test constant used for a target power m. -/
def longExponent (ε : ℝ) (m : ℕ) : ℕ := 2 * ⌈(m : ℝ) / ε⌉₊ + 1

def pairCost (ε : ℝ) (θ : Params) (m : ℕ) : ℝ :=
  2 * θ.longConst (longExponent ε m) + 52 * θ.windowConst (10 * m)

theorem pairCost_nonneg (ε : ℝ) (θ : Params) (m : ℕ) : 0 ≤ pairCost ε θ m :=
  add_nonneg (mul_nonneg zero_le_two (θ.long_nonneg _))
    (mul_nonneg (by norm_num) (θ.window_nonneg _))

theorem failed_bound (hs : X.Stationary) (ht : S.Law X) (hj : S.Large j)
    (hd : d ∈ steps j) (hm : 0 < m) (x : ℤ) :
    (2 : ℝ) ^ (m * j) * X.prob (S.failed j x d) ≤
      2 ^ j * pairCost S.ε S.θ m := by
  let C := S.θ.longConst (longExponent S.ε m)
  let W := S.θ.windowConst (10 * m)
  let L := fun k => longFailure S.A S.b d k x
  let U := fun k => windowFailure S.θ S.b d k x
  have hC : 0 ≤ C := S.θ.long_nonneg _
  have hW : 0 ≤ W := S.θ.window_nonneg _
  have ha : (m : ℝ) ≤ (⌈(m : ℝ) / S.ε⌉₊ : ℝ) * S.ε :=
    (div_le_iff₀ S.ε_pos).mp (Nat.le_ceil _)
  have hp : 0 ≤ (2 : ℝ) ^ (m * j) := by positivity
  have hL : (2 : ℝ) ^ (m * j) * X.prob (fun P => ∃ k ∈ S.longSet j d, L k P) ≤
      2 ^ j * (2 * C) := by
    apply le_trans (weighted_union hp (S.longSet j d) L (fun k => C * ((2 : ℝ) ^ k)⁻¹)
      (fun _ hk => long_tail hs ht ha hk x))
    rw [← mul_sum]
    calc
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left (geometric _) hC
      _ = 2 * C := mul_comm _ _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hU : (2 : ℝ) ^ (m * j) * X.prob (fun P => ∃ k ∈ S.shortSet j d, U k P) ≤
      2 ^ j * (52 * W) := by
    apply le_trans (weighted_const hp (S.shortSet j d) U (fun _ hk => short_tail hs ht hm hk x))
    calc
      _ ≤ 52 * (2 : ℝ) ^ j * W := mul_le_mul_of_nonneg_right
        (by exact_mod_cast shortSet_card hj hd) hW
      _ = _ := by ring
  apply le_trans (mul_le_mul_of_nonneg_left
    (X.prob_or (fun P => ∃ k ∈ S.longSet j d, L k P)
      (fun P => ∃ k ∈ S.shortSet j d, U k P)) hp)
  rw [mul_add, pairCost, mul_add]
  exact add_le_add hL hU

/-- One uniform constant for elementary and enlarged defects. -/
def defectCost (ε : ℝ) (θ : Params) (m : ℕ) : ℝ := 10 * pairCost ε θ (m + 151)

theorem defectCost_nonneg (ε : ℝ) (θ : Params) (m : ℕ) : 0 ≤ defectCost ε θ m :=
  mul_nonneg (by norm_num) (pairCost_nonneg _ _ _)

private theorem origins_bound (hr : r ≤ 2) (j : ℕ) :
    ((origins r j).card : ℝ) ≤ 5 * 2 ^ (100 * j) := by
  rw [origins, offsets_card]
  have hone : 1 ≤ 2 ^ (100 * j) := Nat.one_le_two_pow
  have h := Nat.mul_le_mul_right (2 ^ (100 * j)) hr
  exact_mod_cast (show 2 * (r * 2 ^ (100 * j)) + 1 ≤ 5 * 2 ^ (100 * j) by omega)

private theorem steps_bound (j : ℕ) : ((steps j).card : ℝ) ≤ 2 * 2 ^ (50 * j) := by
  rw [steps, card_range]
  have hone : 1 ≤ 2 ^ (50 * j) := Nat.one_le_two_pow
  exact_mod_cast (show 2 ^ (50 * j) + 1 ≤ 2 * 2 ^ (50 * j) by omega)

/-- For every desired exponent m the enlarged defect probability
at B = 2^j is bounded by defectCost times B^(-m). -/
theorem defect_bound (hs : X.Stationary) (ht : S.Law X) (hj : S.Large j)
    (hr : r ≤ 2) (m : ℕ) :
    (2 : ℝ) ^ (m * j) * X.prob (S.defect r j) ≤ defectCost S.ε S.θ m := by
  let C := pairCost S.ε S.θ (m + 151)
  have hC : 0 ≤ C := pairCost_nonneg _ _ _
  have hp : 0 ≤ (2 : ℝ) ^ ((m + 151) * j) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ (151 * j) by positivity)
  rw [← mul_assoc, ← pow_add, show 151 * j + m * j = (m + 151) * j by ring]
  calc
    _ ≤ ((origins r j).card : ℝ) * ((steps j).card * (2 ^ j * C)) := by
      apply weighted_const hp (origins r j) (fun x P => ∃ d ∈ steps j, S.failed j x d P)
      intro x _
      exact weighted_const hp (steps j) (S.failed j x)
        (fun _ hd => failed_bound hs ht hj hd (by omega : 0 < m + 151) x)
    _ ≤ (5 * 2 ^ (100 * j)) * (2 * 2 ^ (50 * j) * (2 ^ j * C)) :=
      mul_le_mul (origins_bound hr j)
        (mul_le_mul_of_nonneg_right (steps_bound j) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      change _ = 2 ^ (151 * j) * (10 * C)
      rw [show 151 * j = 100 * j + 50 * j + j by omega, pow_add, pow_add]
      ring

variable {J : Finset ℕ}

/-- One extra dyadic exponent pays for the sum over all available
enlarged scales. No bound on the number of these scales is needed. -/
private theorem enlarged_union (hs : X.Stationary) (ht : S.Law X)
    (hj : ∀ i ∈ J, S.Large i) (j m : ℕ) (y : ℤ) :
    (2 : ℝ) ^ (m * j) *
        X.prob (fun P => ∃ i ∈ J, j ≤ 100 * i ∧ S.enlarged i (translate y P)) ≤
      2 * defectCost S.ε S.θ (100 * m + 1) := by
  let C := defectCost S.ε S.θ (100 * m + 1)
  have hc : 0 ≤ C := defectCost_nonneg _ _ _
  have hp : 0 ≤ (2 : ℝ) ^ (m * j) := by positivity
  apply le_trans (weighted_union hp J
    (fun i P => j ≤ 100 * i ∧ S.enlarged i (translate y P))
    (fun i => C * ((2 : ℝ) ^ i)⁻¹) ?_)
  · rw [← mul_sum, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (geometric _) hc
  intro i hi
  by_cases he : j ≤ 100 * i
  · have hu : m * j + i ≤ (100 * m + 1) * i := by
      calc
        _ ≤ m * (100 * i) + i := Nat.add_le_add_right (Nat.mul_le_mul_left m he) _
        _ = _ := by ring
    have hprob : X.prob (fun P => j ≤ 100 * i ∧ S.enlarged i (translate y P)) =
        X.prob (S.enlarged i) := by
      simpa only [he, true_and] using hs.prob_translate y (S.enlarged i)
    rw [hprob]
    exact trade_power (X.prob_nonneg _) hu
      (defect_bound hs ht (hj i hi) (r := 2) le_rfl (100 * m + 1))
  · simp only [he, false_and, Pilot.prob, if_false, Pilot.expect_const, mul_zero]
    positivity

def badCost (ε : ℝ) (θ : Params) (m : ℕ) : ℝ :=
  6 * defectCost ε θ (100 * (m + 10) + 1)

theorem badCost_nonneg (ε : ℝ) (θ : Params) (m : ℕ) : 0 ≤ badCost ε θ m :=
  mul_nonneg (by norm_num) (defectCost_nonneg _ _ _)

/-- The bad-pair bound is uniform over the finite scale set J, box
radius, law and color. The resulting constants depend on both
functions of the decay exponent in the pilot parameters. -/
theorem bad_bound (hs : X.Stationary) (ht : S.Law X)
    (hj : ∀ i ∈ J, S.Large i) (j m : ℕ) :
    (2 : ℝ) ^ (m * j) * X.prob (S.bad J j) ≤ badCost S.ε S.θ m := by
  let C := defectCost S.ε S.θ (100 * (m + 10) + 1)
  have hc : 0 ≤ C := defectCost_nonneg _ _ _
  have hy : ((offsets (2 ^ (10 * j))).card : ℝ) ≤ 3 * 2 ^ (10 * j) := by
    rw [offsets_card]
    have hone : 1 ≤ (2 : ℕ) ^ (10 * j) := Nat.one_le_two_pow
    exact_mod_cast (show 2 * (2 : ℕ) ^ (10 * j) + 1 ≤ 3 * 2 ^ (10 * j) by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ (10 * j) by positivity)
  rw [← mul_assoc, ← pow_add, show 10 * j + m * j = (m + 10) * j by ring]
  calc
    _ ≤ ((offsets (2 ^ (10 * j))).card : ℝ) * (2 * C) :=
      weighted_const (by positivity) (offsets (2 ^ (10 * j)))
        (fun y P => ∃ i ∈ J, j ≤ 100 * i ∧ S.enlarged i (translate y P))
        (fun y _ => enlarged_union hs ht hj j (m + 10) y)
    _ ≤ 3 * 2 ^ (10 * j) * (2 * C) := mul_le_mul_of_nonneg_right hy (by positivity)
    _ = _ := by
      change _ = 2 ^ (10 * j) * (6 * C)
      ring

end DefectSystem
#print axioms DefectSystem.long_tail
#print axioms DefectSystem.short_tail
#print axioms DefectSystem.defect_bound
#print axioms DefectSystem.bad_bound

end PilotTransfer
