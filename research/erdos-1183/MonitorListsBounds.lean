import MonitorListsRows
import MonitorListsTail

/-!
# Weighted sums controlled by fixed product tests

Record masses are fixed before the factors are supplied. A is the
individual normalized product ceiling, and H the scaled mass threshold.
The price includes all lists, even those omitting the site in question.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists.System
variable {α β : Type} (D : MonitorLists.System α β)

theorem value_le {F : α × β → ℝ} (hf : D.Factors F) (w : α) (hw : w ∈ D.U) :
    D.value F w ≤ (2:ℝ)^D.m := by
  calc
    _ ≤ ∏ _b ∈ D.labels w, (2:ℝ) := prod_le_prod (hf.lo w hw) (hf.hi w hw)
    _ = (2:ℝ)^(D.labels w).card := by simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (D.length w hw)

def Tests (S : Finset (List α)) (t : ℕ) : Prop :=
  ∀ l ∈ S, MonitorLists.valid D.step l ∧ l.length = t

def Passed (S : Finset (List α)) (t : ℕ) (x : ℝ) (F : α × β → ℝ) : Prop :=
  ∀ l ∈ S, (∏ z ∈ D.row l, F z) ≤ (x / 16)^t

def price (S : Finset (List α)) (t : ℕ) (x : ℝ) : ℝ :=
  S.card / (x / 16)^t

/-- Detecting a single tail before the signs are chosen. -/
theorem test_tail {t : ℕ} {A H x : ℝ} (ht : 0 < t) (ha : 0 ≤ A)
    (hh : 0 < H) (hx : 0 < x) (hl : (D.blocked t : ℝ) * A ≤ H/2) :
    ∃ S : Finset (List α), D.Tests S t ∧
      price S t x ≤ 2 * (D.U.card + 1 : ℝ) * (32/H)^t ∧
      ∀ F : α × β → ℝ, D.Factors F →
        (∀ w ∈ D.U, D.p w * D.value F w ≤ A) →
        D.Passed S t x F → D.tail (D.value F) x * x ≤ H := by
  by_cases hxH : x ≤ H
  · refine ⟨∅,by simp [Tests],?_,?_⟩
    · simp only [price,card_empty,Nat.cast_zero,zero_div]
      positivity
    · intro F _ _ _
      exact (mul_le_of_le_one_left hx.le (D.tail_le _ _)).trans hxH
  let y : ℝ := (D.U.card + 1 : ℝ) * (2*x/H)^t
  let n : ℕ := ⌈y⌉₊
  have hy : 1 ≤ y := by
    have hbase : 1 ≤ 2*x/H := by
      rw [le_div_iff₀ hh]
      linarith
    exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hbase)
  have hn : y ≤ (n:ℝ) := Nat.le_ceil _
  have hN : (n:ℝ) ≤ 2*y := by
    have hceil : (n:ℝ) < y+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hn' : (D.U.card : ℝ) < (H/x/2)^t * n := by
    calc
      _ < (D.U.card : ℝ) + 1 := lt_add_one _
      _ = (H/x/2)^t * y := by
        dsimp [y]
        rw [mul_left_comm, ← mul_pow, show H/x/2 * (2*x/H) = 1 by field_simp, one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  have hcost : (D.blocked t : ℝ) * (A/x) ≤ H/x/2 := by
    rw [← mul_div_assoc,div_right_comm H x]
    exact div_le_div_of_nonneg_right hl hx.le
  obtain ⟨S,hs,hvalid,hcatch⟩ := D.list_family t n (H/x) (A/x)
    (by positivity) ((div_le_one hx).mpr (lt_of_not_ge hxH).le) (by positivity) hcost hn'
  refine ⟨S,hvalid,?_,?_⟩
  · calc
      price S t x ≤ 2*y / (x/16)^t := by
        exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) (by positivity)
      _ = _ := by
        dsimp [y]
        rw [← mul_assoc,mul_div_assoc,← div_pow,show 2*x/H/(x/16) = 32/H by field_simp; norm_num]
  intro F hf hprod hall
  by_contra! h
  have ht' : H/x ≤ D.tail (D.value F) x := ((div_lt_iff₀ hx).mpr h).le
  obtain ⟨l,hl',hin⟩ := hcatch (D.high (D.value F) x) (filter_subset _ _) ht' (by
    intro w hw
    obtain ⟨hwU,hwP⟩ := mem_filter.mp hw
    rw [le_div_iff₀ hx]
    exact (mul_le_mul_of_nonneg_left hwP (D.nonneg w hwU)).trans (hprod w hwU))
  have low := D.row_lower hf (hvalid l hl').1 hx (fun w hw => (mem_filter.mp (hin w hw)).2)
  rw [(hvalid l hl').2] at low
  exact (not_lt.mpr (low.trans (hall l hl')))
    (pow_lt_pow_left₀ (by linarith) (by positivity) ht.ne')

#print axioms test_tail
end MonitorLists.System
