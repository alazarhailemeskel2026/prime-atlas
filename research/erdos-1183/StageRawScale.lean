import StageRaw
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Incident charges from individual scales

Only rows in the local family and current late tests enter this
calculation. The two classes of individual rows each contribute at most
one allowance at a scale after the extra loss on unrestricted rows
is dropped. A polynomial bound on the number of entries of a row is
enough. We give a sufficient logarithmic depth bound for this input.

For n ≥ 1 and t = max(n,M) the total charge at a site is bounded by
(16C+4)t^(2d+2) 2^(-t^0.91) when tables have size at most Cm^d.
This finite bound also applies if the local range of scales is empty.
-/

set_option autoImplicit false
open Finset PredictableSigns StageBudgets Real
open scoped Classical
noncomputable section

namespace StageRaw

variable {V I J : Type} {n M m d : ℕ} {C : ℝ}

theorem allowance_pos (m : ℕ) : 0 < allowance m := rpow_pos_of_pos (by norm_num) _

theorem allowance_anti {t m : ℕ} (h : t ≤ m) : allowance m ≤ allowance t :=
  rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num)))

/-- The direct tests up to scale n^1.1 also have scales at most n². -/
theorem late_scale_le (hn : 1 ≤ n) (hm : (m : ℝ) ≤ (n : ℝ) ^ (1.1 : ℝ)) :
    m ≤ n ^ 2 := by
  have h := hm.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    (by norm_num : (1.1 : ℝ) ≤ ((2 : ℕ) : ℝ)))
  rw [rpow_natCast] at h
  exact_mod_cast h

theorem depth_power {a : ℝ} {t : Plan V} (hm : 0 < m)
    (ht : (t.depth : ℝ) ≤ a + logb 2 m * d) :
    ((2 ^ t.depth : ℕ) : ℝ) ≤ (2 : ℝ) ^ a * (m : ℝ) ^ d := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have he := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht
  rw [rpow_natCast, rpow_add (by norm_num), rpow_mul_natCast (by norm_num),
    rpow_logb (by norm_num) (by norm_num) hp] at he
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using he

private theorem sum_by_scale {D : Finset I} {s : I → ℕ} {f : I → ℝ}
    {t B : ℕ} (hr : ∀ i ∈ D, t ≤ s i ∧ s i ≤ B) (hc : 0 ≤ C)
    (h : ∀ j : ℕ, t ≤ j → j ≤ B → (∑ i ∈ D with s i = j, f i) ≤ C) :
    ∑ i ∈ D, f i ≤ ((B : ℝ) + 1) * C := by
  have hs : ∀ i ∈ D, s i ∈ Icc t B := fun i hi => mem_Icc.mpr (hr i hi)
  have hh : Icc t B ⊆ range (B + 1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  rw [← sum_fiberwise_of_maps_to hs]
  apply le_trans (sum_le_sum (fun j hj => h j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast (card_le_card hh).trans (card_range _).le

section Rows

variable [Fintype V]

theorem table_size (r : Row V ℝ) {t : Plan V} (ht : t.sites.Nodup)
    (hr : (rowSupport r).card ≤ m)
    (hd : ((2 ^ t.depth : ℕ) : ℝ) ≤ C * (m : ℝ) ^ d) :
    ((r.table t []).length : ℝ) ≤ C * (m : ℝ) ^ (d + 1) := by
  have hs : (t.sites.filter r.support).toFinset ⊆ rowSupport r := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hv)).2⟩
  have hl := (card_le_card hs).trans hr
  rw [List.toFinset_card_of_nodup (ht.filter _)] at hl
  calc
    _ ≤ ((t.sites.filter r.support).length : ℝ) * ((2 ^ t.depth : ℕ) : ℝ) :=
      by exact_mod_cast r.witness_count t
    _ ≤ (m : ℝ) * (C * (m : ℝ) ^ d) := mul_le_mul (Nat.cast_le.mpr hl) hd
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [pow_succ]; ring

/-- Combine the two individual-row allowances from a scale and a
fixed site. A larger cap or a positive unrestricted surcharge is harmless. -/
theorem row_mass_of_split (r : I → Row V ℝ) (A : Finset I) (sep : I → Prop)
    (budget : I → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcap : ∀ i ∈ A, (2 : ℝ) ^ budget i ≤ (r i).cap)
    (hs : (∑ i ∈ A with sep i, (2 : ℝ) ^ (-budget i)) ≤ allowance m)
    (hu : (∑ i ∈ A with ¬sep i,
      (2 : ℝ) ^ (-budget i + γ * (rowSupport (r i)).card)) ≤ allowance m) :
    (∑ i ∈ A, 1 / (r i).cap) ≤ 2 * allowance m := by
  have h₁ (i : I) (hi : i ∈ A) : 1 / (r i).cap ≤ (2 : ℝ) ^ (-budget i) := by
    rw [rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by positivity) (hcap i hi)
  rw [← sum_filter_add_sum_filter_not A sep, two_mul]
  apply add_le_add
  · exact le_trans (sum_le_sum fun i hi => h₁ i (mem_filter.mp hi).1) hs
  · apply le_trans _ hu
    apply sum_le_sum
    intro i hi
    exact (h₁ i (mem_filter.mp hi).1).trans
      (rpow_le_rpow_of_exponent_le (by norm_num)
        (le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))))

end Rows
section Incidence

variable [Fintype V] [LinearOrder V] {P : Stage V I ℝ} {D : I → Plan V}
  {L : Finset I} {bad : J → Finset (Config V)} {F : Finset J} {U : J → Finset V}
  {s : I → ℕ} {r : J → ℕ}

/-- Rows through a fixed site and of one particular scale. -/
def rowsAt (P : Stage V I ℝ) (L : Finset I) (s : I → ℕ) (v : V) (m : ℕ) :=
  (L.filter fun i => v ∈ rowSupport (P.row i)).filter fun i => s i = m

def testsAt (F : Finset J) (U : J → Finset V) (r : J → ℕ) (v : V) (m : ℕ) :=
  (F.filter fun j => v ∈ U j).filter fun j => r j = m

/-- Only the local individual rows go into L. The direct raw tests
have their own index set F, supports U and scale function r. -/
structure ScaleInput (n M : ℕ) (C : ℝ) (d : ℕ)
    (P : Stage V I ℝ) (D : I → Plan V) (L : Finset I)
    (bad : J → Finset (Config V)) (F : Finset J) (U : J → Finset V)
    (s : I → ℕ) (r : J → ℕ) : Prop where
  row_range : ∀ i ∈ L, max n M ≤ s i ∧ s i ≤ n ^ 2
  raw_range : ∀ j ∈ F, max n M ≤ r j ∧ r j ≤ n ^ 2
  row_size : ∀ i ∈ L, (rowSupport (P.row i)).card ≤ s i
  raw_size : ∀ j ∈ F, (U j).card ≤ r j
  table_length : ∀ i ∈ L,
    (((P.row i).table (D i) []).length : ℝ) ≤ C * (s i : ℝ) ^ d
  row_mass : ∀ v m, max n M ≤ m → m ≤ n ^ 2 →
    (∑ i ∈ rowsAt P L s v m, 1 / (P.row i).cap) ≤ 2 * allowance m
  raw_mass : ∀ v m, max n M ≤ m → m ≤ n ^ 2 →
    (∑ j ∈ testsAt F U r v m, probability (bad j)) ≤ allowance m

theorem ScaleInput.row_total (h : ScaleInput n M C d P D L bad F U s r)
    (hc : 0 ≤ C) (v : V) :
    (∑ i ∈ L with v ∈ rowSupport (P.row i), rowCharge (P.row i) (D i)) ≤
      (((n ^ 2 : ℕ) : ℝ) + 1) *
        (4 * (C * ((max n M : ℕ) : ℝ) ^ (2 * d)) * (2 * allowance (max n M))) := by
  have ha := allowance_pos (max n M)
  apply sum_by_scale (fun i hi => h.row_range i (mem_filter.mp hi).1) (by positivity)
  intro m hm hu
  let t := max n M
  let p := C * (t : ℝ) ^ (2 * d)
  have hp : 0 ≤ p := by unfold p; positivity
  have hm' : (m : ℝ) ≤ (t : ℝ) ^ 2 := by
    exact_mod_cast hu.trans (Nat.pow_le_pow_left (show n ≤ t from le_max_left _ _) 2)
  have hrow : ∀ i ∈ rowsAt P L s v m, rowCharge (P.row i) (D i) ≤
      4 * p * (1 / (P.row i).cap) := by
    intro i hi
    obtain ⟨hi', he⟩ := mem_filter.mp hi
    have ht := h.table_length i (mem_filter.mp hi').1
    rw [he] at ht
    have hlength : (((P.row i).table (D i) []).length : ℝ) ≤ p := by
      apply ht.trans
      unfold p
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' d) hc
    rw [rowCharge, ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (zero_le_one.trans (P.row i).initial)
    exact mul_le_mul_of_nonneg_left hlength (by norm_num)
  apply le_trans (sum_le_sum hrow)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * p)
  exact (h.row_mass v m hm hu).trans (mul_le_mul_of_nonneg_left (allowance_anti hm) zero_le_two)

theorem ScaleInput.raw_total (h : ScaleInput n M C d P D L bad F U s r) (v : V) :
    (∑ j ∈ F with v ∈ U j, fairCharge bad j) ≤
      (((n ^ 2 : ℕ) : ℝ) + 1) * (2 * allowance (max n M)) := by
  apply sum_by_scale (fun j hj => h.raw_range j (mem_filter.mp hj).1)
    (mul_nonneg zero_le_two (allowance_pos _).le)
  intro m hm hu
  simp_rw [fairCharge_eq]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((h.raw_mass v m hm hu).trans (allowance_anti hm)) zero_le_two

/-- Total incidence in the sum-indexed family. -/
theorem ScaleInput.incidence_bound (h : ScaleInput n M C d P D L bad F U s r)
    (hc : 0 ≤ C) (hn : 1 ≤ n) (v : V) :
    incidence P D L bad F U v ≤
      (16 * C + 4) * ((max n M : ℕ) : ℝ) ^ (2 * d + 2) * allowance (max n M) := by
  let t := max n M
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast hn.trans (le_max_left n M)
  have ha := allowance_pos t
  have hb : ((n ^ 2 : ℕ) : ℝ) + 1 ≤ 2 * (t : ℝ) ^ 2 := by
    have h₀ : ((n ^ 2 : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (show n ≤ t from le_max_left _ _) 2
    linarith [one_le_pow₀ ht (n := 2)]
  have hp : 2 * allowance t ≤ (t : ℝ) ^ (2 * d) * (2 * allowance t) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht)
  apply le_trans (add_le_add (h.row_total hc v) (h.raw_total v))
  calc
    _ ≤ 2 * (t : ℝ) ^ 2 * (4 * (C * (t : ℝ) ^ (2 * d)) * (2 * allowance t)) +
        2 * (t : ℝ) ^ 2 * ((t : ℝ) ^ (2 * d) * (2 * allowance t)) :=
      add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
        (mul_le_mul hb hp (by positivity) (by positivity))
    _ = _ := by
      change _ = (16 * C + 4) * (t : ℝ) ^ (2 * d + 2) * allowance t
      rw [pow_add]
      ring

end Incidence

#print axioms depth_power
#print axioms table_size
#print axioms row_mass_of_split
#print axioms ScaleInput.incidence_bound

end StageRaw
