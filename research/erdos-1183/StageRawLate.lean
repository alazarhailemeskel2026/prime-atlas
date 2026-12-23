import StageRawIncidence
import StageRawBalance

/-!
# Late tests with explicit stage and size bounds

For m at least the common cutoff, the stage floor(0.994 log₂ m)
occurs strictly after all trigger stages. It has n ≤ m ≤ n^1.1.
Two uniform bounds are assumed at this stage. The number of tests
through each site is at most 2^(K m^0.994) and the marker supply
retained in each test is at least m^0.998 − H m^0.25 distinct sites.
These imply the required incidence for the two-sided raw test.

The joint table law is then specialized to these tests. Its row
inputs concern just the local individual rows. All rows, including
external rows, satisfy their actual caps on every accepted assignment.
-/

set_option autoImplicit false
open Finset PredictableSigns StageBudgets Real
open scoped Classical
noncomputable section

namespace StageRaw

variable {K H C : ℝ} {d M i m : ℕ}

def lateStage (m : ℕ) : ℕ := ⌊0.994 * logb 2 m⌋₊

def triggerEnd (m : ℕ) : ℕ := ⌊0.990 * logb 2 m⌋₊

/-- Both stage inequalities include the effects of rounding down. -/
theorem late_stage_bounds (hm : 2 ^ 250 ≤ m) :
    triggerEnd m < lateStage m ∧ 2 ^ lateStage m ≤ m ∧
      (m : ℝ) ≤ ((2 ^ lateStage m : ℕ) : ℝ) ^ (1.1 : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hm)
  have hm' : (250 : ℝ) ≤ logb 2 m := by
    rw [le_logb_iff_rpow_le (by norm_num) hm0,
      show (250 : ℝ) = ((250 : ℕ) : ℝ) by norm_num, rpow_natCast]
    exact_mod_cast hm
  have hl : 0 ≤ logb 2 m := by linarith
  have h₁ : (triggerEnd m : ℝ) ≤ 0.990 * logb 2 m := Nat.floor_le (by positivity)
  have h₂ : (lateStage m : ℝ) ≤ 0.994 * logb 2 m := Nat.floor_le (by positivity)
  have h₃ : 0.994 * logb 2 m < (lateStage m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hst : (triggerEnd m : ℝ) < lateStage m := by linarith only [h₁, h₃, hm']
  refine ⟨Nat.cast_lt.mp hst, ?_, ?_⟩
  · have h : (2 : ℝ) ^ (lateStage m : ℝ) ≤ (m : ℝ) :=
      (le_logb_iff_rpow_le (by norm_num) hm0).mp (by linarith only [h₂, hl])
    rw [rpow_natCast] at h
    exact_mod_cast h
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast_mul (by norm_num),
      ← logb_le_iff_le_rpow (by norm_num) hm0]
    linarith only [h₃, hm']

/-- A numerical cutoff independent of the actual test family. -/
structure LateThreshold (K H : ℝ) (M : ℕ) : Prop where
  large : 2 ^ 250 ≤ M
  cost : ∀ m : ℕ, M ≤ m →
    K * (m : ℝ) ^ (0.994 : ℝ) + 1 + (m : ℝ) ^ (0.91 : ℝ) ≤ (m : ℝ) ^ (0.998 : ℝ) / 8
  omissions : ∀ m : ℕ, M ≤ m →
    2 * H * (m : ℝ) ^ (0.25 : ℝ) ≤ (m : ℝ) ^ (0.998 : ℝ)

theorem late_threshold_eventually (K H : ℝ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, LateThreshold K H M := by
  obtain ⟨A, hA⟩ := eventually_power (by norm_num : (0 : ℝ) < 0.004) (8 * (K + 2))
  obtain ⟨B, hB⟩ := eventually_power (by norm_num : (0 : ℝ) < 0.748) (2 * H)
  refine ⟨max (2 ^ 250) (max A B), ?_⟩
  intro M hM
  obtain ⟨hp, h⟩ := max_le_iff.mp hM
  obtain ⟨ha, hb⟩ := max_le_iff.mp h
  have hlarge : 1 ≤ M := Nat.one_le_two_pow.trans hp
  refine ⟨hp, ?_, ?_⟩
  · intro m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hlarge.trans hm
    have he := mul_le_mul_of_nonneg_right (hA m (ha.trans hm))
      (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (0.994 : ℝ))
    rw [← rpow_add (zero_lt_one.trans_le hm'), show (0.004 : ℝ) + 0.994 = 0.998 by norm_num] at he
    have h₁ := one_le_rpow hm' (by norm_num : (0 : ℝ) ≤ 0.994)
    have h₂ := rpow_le_rpow_of_exponent_le hm' (by norm_num : (0.91 : ℝ) ≤ 0.994)
    linarith only [he, h₁, h₂]
  · intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hlarge.trans hm
    apply le_trans (mul_le_mul_of_nonneg_right (hB m (hb.trans hm)) (by positivity))
    rw [← rpow_add hm']
    norm_num

/-- A common cutoff for the table and late tests at every stage. -/
theorem combined_cutoff (hc : 0 ≤ C) (d : ℕ) (K H : ℝ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Threshold C d M ∧ LateThreshold K H M := by
  obtain ⟨a, ha⟩ := threshold_eventually hc d
  obtain ⟨b, hb⟩ := late_threshold_eventually K H
  exact ⟨max a b, fun M hM => ⟨ha M ((le_max_left _ _).trans hM),
    hb M ((le_max_right _ _).trans hM)⟩⟩

variable {V J : Type} [Fintype V] [LinearOrder V] {F : Finset J}
  {U : J → Finset V} {r : J → ℕ}

/-- Marker supply turns the exact fair-cube estimate into a bound
in the scale alone. -/
theorem late_probability_scale {S : Finset V}
    (hs : (m : ℝ) ^ (0.998 : ℝ) ≤ 2 * S.card) :
    probability (lateFailure S) ≤ (2 : ℝ) ^ (1 - (m : ℝ) ^ (0.998 : ℝ) / 8) := by
  apply le_trans (late_probability S)
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ balanceRate_pos.le balanceRate_le S.card) zero_le_two)
  rw [← rpow_mul_natCast (by norm_num)]
  calc
    _ = (2 : ℝ) ^ (1 + (-0.25 : ℝ) * S.card) := by rw [rpow_add (by norm_num), rpow_one]
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])

/-- The bound permits repeated tests counted with their multiplicity. -/
theorem late_mass (ht : LateThreshold K H M) (hm : M ≤ m)
    (A : Finset J) (hc : (A.card : ℝ) ≤ 2 ^ (K * (m : ℝ) ^ (0.994 : ℝ)))
    (hs : ∀ j ∈ A, (m : ℝ) ^ (0.998 : ℝ) ≤ 2 * (U j).card) :
    (∑ j ∈ A, probability (lateFailure (U j))) ≤ allowance m := by
  apply le_trans (sum_le_sum fun j hj => late_probability_scale (hs j hj))
  rw [sum_const, nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← rpow_add (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ht.cost m hm])

/-- A test family attached to a single stage, with the marker and
count estimates supplied by the preceding construction. -/
structure LateTests (i M : ℕ) (K H : ℝ) (F : Finset J) (U : J → Finset V)
    (r : J → ℕ) : Prop where
  stage : ∀ j ∈ F, lateStage (r j) = i
  lower : ∀ j ∈ F, M ≤ r j
  size : ∀ j ∈ F, (U j).card ≤ r j
  markers : ∀ j ∈ F, (r j : ℝ) ^ (0.998 : ℝ) ≤ (U j).card + H * (r j : ℝ) ^ (0.25 : ℝ)
  count : ∀ v m, max (2 ^ i) M ≤ m → m ≤ (2 ^ i) ^ 2 →
    ((testsAt F U r v m).card : ℝ) ≤ 2 ^ (K * (m : ℝ) ^ (0.994 : ℝ))

omit [Fintype V] in
theorem LateTests.range (h : LateTests i M K H F U r) (ht : LateThreshold K H M)
    {j : J} (hj : j ∈ F) :
    triggerEnd (r j) < i ∧ max (2 ^ i) M ≤ r j ∧ r j ≤ (2 ^ i) ^ 2 := by
  have hg := late_stage_bounds (ht.large.trans (h.lower j hj))
  rw [h.stage j hj] at hg
  exact ⟨hg.1, max_le hg.2.1 (h.lower j hj), late_scale_le Nat.one_le_two_pow hg.2.2⟩

omit [Fintype V] in
theorem LateTests.supply (h : LateTests i M K H F U r) (ht : LateThreshold K H M)
    {j : J} (hj : j ∈ F) :
    (r j : ℝ) ^ (0.998 : ℝ) ≤ 2 * (U j).card := by
  linarith only [h.markers j hj, ht.omissions (r j) (h.lower j hj)]

theorem LateTests.mass (h : LateTests i M K H F U r) (ht : LateThreshold K H M)
    (v : V) (m : ℕ) (hm : max (2 ^ i) M ≤ m) (hu : m ≤ (2 ^ i) ^ 2) :
    (∑ j ∈ testsAt F U r v m, probability (lateFailure (U j))) ≤ allowance m := by
  apply late_mass ht ((le_max_right _ _).trans hm) _ (h.count v m hm hu)
  intro j hj
  obtain ⟨hj', he⟩ := mem_filter.mp hj
  rw [← he]
  exact h.supply ht (mem_filter.mp hj').1

variable {I β : Type} {P : Stage V I ℝ} {D : I → Plan V} {t : Plan V}
  {L : Finset I} {s : I → ℕ} {p : ℝ → V → β} {q : V → β} {τ : ℝ}

/-- The law corresponding to the literal one-tenth tests. -/
theorem ScaleInput.table_late [LinearOrder β]
    (h : ScaleInput (2 ^ i) M C d P D L (fun j => lateFailure (U j)) F U s r)
    (hM : Threshold C d M) (ht : t.sites.Pairwise (· < ·))
    (hp : PlanBlocks t q) (hq : Monotone q) (hd : ∀ i ∈ L, (D i).Inside t)
    (hl : WithinBlocks q L (fun i => rowSupport (P.row i)))
    (hr : WithinBlocks q F U) :
    TableLaw P t D L (fun j => lateFailure (U j)) F q (tau (2 ^ i) M) :=
  h.table_law hM ht hp hq hd hl hr (late_localized F U) (late_symmetric F U)
    (fun _ _ => late_empty)

theorem TableLaw.balanced
    (h : TableLaw P t D L (fun j => lateFailure (U j)) F q τ)
    {x : Config V} (hx : x ∈ accepted P D L (fun j => lateFailure (U j)) F)
    {j : J} (hj : j ∈ F) : Balanced (U j) x :=
  not_not.mp fun hn => h.tests x hx j hj (mem_lateFailure.mpr hn)

/-- Combined application from the two families of scale inputs.
The local table length and row mass can be furnished by table_size
and row_mass_of_split. No raw probability bound remains as an input. -/
theorem LateTests.table_law [LinearOrder β]
    (h : LateTests i M K H F U r) (htest : LateThreshold K H M)
    (hM : Threshold C d M) (hn : Nested p)
    (ht : t.sites.Pairwise (· < ·)) (hp : PlanBlocks t (stageBlocks p (2 ^ i)))
    (hq : Monotone (stageBlocks p (2 ^ i))) (hd : ∀ a ∈ L, (D a).Inside t)
    (hl : ScaleBlocks p L (fun a => rowSupport (P.row a)) s)
    (hr : ScaleBlocks p F U r)
    (hrange : ∀ a ∈ L, max (2 ^ i) M ≤ s a ∧ s a ≤ (2 ^ i) ^ 2)
    (hsize : ∀ a ∈ L, (rowSupport (P.row a)).card ≤ s a)
    (hlength : ∀ a ∈ L,
      (((P.row a).table (D a) []).length : ℝ) ≤ C * (s a : ℝ) ^ d)
    (hmass : ∀ v m, max (2 ^ i) M ≤ m → m ≤ (2 ^ i) ^ 2 →
      (∑ a ∈ rowsAt P L s v m, 1 / (P.row a).cap) ≤ 2 * allowance m) :
    TableLaw P t D L (fun j => lateFailure (U j)) F (stageBlocks p (2 ^ i))
      (tau (2 ^ i) M) := by
  have hs : ScaleInput (2 ^ i) M C d P D L (fun j => lateFailure (U j)) F U s r :=
    ⟨hrange, fun _ hj => (h.range htest hj).2, hsize, h.size, hlength, hmass, h.mass htest⟩
  exact hs.table_late hM ht hp hq hd (hl.within hn (fun a ha => (hrange a ha).2))
    (hr.within hn (fun _ hj => (h.range htest hj).2.2))

#print axioms late_stage_bounds
#print axioms late_threshold_eventually
#print axioms combined_cutoff
#print axioms late_probability_scale
#print axioms late_mass
#print axioms LateTests.supply
#print axioms LateTests.mass
#print axioms TableLaw.balanced
#print axioms LateTests.table_law

end StageRaw

