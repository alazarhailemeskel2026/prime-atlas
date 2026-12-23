import GeoLabelMatrixData

/-!
# Completing the low matrix alphabet

At exponent j the key has two vectors of cells and one rounding bit.
The scale inequality F ≤ Q and the upper size bound on Q give a cost
at most a constant times j³. For every u ≥ 1, the sum of j³ over any
subset with j⁴ < u is less than u. Thus the cost of completing a
prescribed matrix tail at one position is at most linear in u.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Finset Real

noncomputable section

namespace Table

variable {σ γ α : Type*} {P : α → Prop}
variable (M : Table σ γ) {A u : ℝ}

/-- In Section 11 this bound holds with A = 4c/s. -/
def Sized (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ j ≥ M.first, logb 2 (M.scale j).Q ≤ 1 + A * (j:ℝ)^3

theorem sized_of_moduli (ha : 0 ≤ A)
    (h : ∀ j ≥ M.first, ((M.scale j).Q:ℝ) ≤
      (2:ℝ)^(1 + A * ((j:ℝ)^4)^(0.75:ℝ))) : M.Sized A := by
  refine ⟨ha, ?_⟩
  intro j hj
  have hp : (0:ℝ) < (M.scale j).Q := by exact_mod_cast (M.scale j).qpos
  have hh := h j hj
  rw [← rpow_natCast_mul (Nat.cast_nonneg j),
    show ((4:ℕ):ℝ)*0.75 = ((3:ℕ):ℝ) by norm_num, rpow_natCast] at hh
  exact (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).mpr hh

def alphabetRate (s : ℕ) (A : ℝ) := 1 + 2*(s:ℝ)*(1+A)

private theorem value_cost [Fintype σ] (x d : α → ℕ) (z j : ℕ) :
    Cost P (fun a => M.value (x a) (d a) z j)
      ((M.scale j).Q^(2*Fintype.card σ) * 2) := by
  let S := M.scale j
  let V (a : α) := M.sample (x a) (d a) z j
  have hX : Cost P (fun a => (V a).x S 0) (S.Q^Fintype.card σ) :=
    Cost.power (fun l => Cost.bounded fun a _ => (V a).x_range S 0 l)
  have hZ : Cost P (fun a => (V a).z S 0) (S.F^Fintype.card σ) := by
    apply Cost.power
    intro l
    exact Cost.modulo (fun a => ⌊units S.F S.Q (dot ((V a).Y S 0 l) ((V a).x S 0))⌋)
      S.fpos
  have hF : S.F ≤ S.Q :=
    (Nat.le_mul_of_pos_left S.F S.ppos).trans S.product
  have hB : Cost P (fun a => (V a).grid.parity 0) 2 :=
    Cost.modulo (fun a => (V a).grid.ticks 0) (by decide)
  apply (hX.pair (hZ.pair hB)).bound
  rw [← mul_assoc, two_mul, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF _))

private theorem value_bits [Fintype σ] (h : M.Sized A) (x d : α → ℕ) (z j : ℕ)
    (hj : M.first ≤ j) :
    Bits P (fun a => M.value (x a) (d a) z j)
      (alphabetRate (Fintype.card σ) A * (j:ℝ)^3) := by
  have hQ := (M.scale j).qpos
  have hQ' : 0 < ((M.scale j).Q:ℝ) := by exact_mod_cast hQ
  have h₁ : 1 ≤ (j:ℝ)^3 := one_le_pow₀ (by exact_mod_cast M.positive.trans hj)
  apply (Bits.of_count (Nat.mul_pos (Nat.pow_pos hQ) (by decide))
    (M.value_cost (P:=P) x d z j)).bound
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, logb_mul (by positivity) (by norm_num),
    logb_pow, logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  unfold alphabetRate
  push_cast
  have hs : logb 2 (M.scale j).Q ≤ (1 + A)*(j:ℝ)^3 := by
    linarith only [h.2 j hj, h₁]
  linarith only [h₁, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (Fintype.card σ))]

def missing (u : ℝ) : Finset ℕ :=
  (range ⌈u⌉₊).filter (fun j => M.first ≤ j ∧ ((j^4:ℕ):ℝ) < u)

theorem missing_iff {j : ℕ} :
    j ∈ M.missing u ↔ M.first ≤ j ∧ ((j^4:ℕ):ℝ) < u := by
  rw [missing, mem_filter]
  refine and_iff_right_of_imp (fun h => mem_range.mpr ?_)
  have h₁ := le_self_pow₀ (M.positive.trans h.1) (by decide : 4 ≠ 0)
  exact h₁.trans_lt (Nat.lt_ceil.mpr h.2)

private theorem missing_sum (hu : 1 ≤ u) :
    (∑ j ∈ M.missing u, (j:ℝ)^3) ≤ u := by
  let S := M.missing u
  by_cases h : S.Nonempty
  · let j := S.max' h
    have hs : S ⊆ Icc 1 j := fun r hr =>
      mem_Icc.mpr ⟨M.positive.trans (M.missing_iff.mp hr).1, S.le_max' r hr⟩
    have hc : S.card ≤ j := (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
    have hj : (j:ℝ)^4 < u := by exact_mod_cast (M.missing_iff.mp (S.max'_mem h)).2
    calc
      _ ≤ ∑ _r ∈ S, (j:ℝ)^3 := sum_le_sum fun r hr =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (S.le_max' r hr)) _
      _ = (S.card:ℝ) * (j:ℝ)^3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (j:ℝ) * (j:ℝ)^3 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
      _ = (j:ℝ)^4 := by ring
      _ ≤ _ := hj.le
  · change (∑ j ∈ S, (j:ℝ)^3) ≤ u
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    linarith

variable [Fintype σ]

/-- The projected matrix component of the key V_u. -/
def upper (u : ℝ) (x d : α → ℕ) (a : α) (z j : ℕ) (_ : M.first ≤ j)
    (_ : u ≤ ((j^4:ℕ):ℝ)) :=
  M.value (x a) (d a) z j

theorem complete (h : M.Sized A) (hu : 1 ≤ u) (x d : α → ℕ) (z : ℕ)
    (hv : ∀ a, P a → ∀ b, P b → M.upper u x d a z = M.upper u x d b z) :
    Bits P (fun a => M.letters x d a z) (alphabetRate (Fintype.card σ) A * u) := by
  let S := M.missing u
  let v (a : α) (j : ↥S) := M.value (x a) (d a) z j.val
  have hc := Bits.product (P:=P) (v:=v)
    (u:=fun j => alphabetRate (Fintype.card σ) A * (j.val:ℝ)^3)
    (fun j => M.value_bits h x d z j.val (M.missing_iff.mp j.property).1)
  have hm : 0 ≤ alphabetRate (Fintype.card σ) A := by
    have := h.1
    unfold alphabetRate
    positivity
  change Bits P v (∑ j : ↥S, alphabetRate (Fintype.card σ) A * (j.val:ℝ)^3) at hc
  rw [← mul_sum, sum_coe_sort S (fun j => (j:ℝ)^3)] at hc
  apply (hc.bound (mul_le_mul_of_nonneg_left (M.missing_sum hu) hm)).determines
  intro a ha b hb he
  funext j hj
  by_cases ht : u ≤ ((j^4:ℕ):ℝ)
  · exact congrFun (congrFun (congrFun (hv a ha b hb) j) hj) ht
  · exact congrFun he ⟨j, M.missing_iff.mpr ⟨hj, lt_of_not_ge ht⟩⟩

#print axioms sized_of_moduli
#print axioms complete

end Table

end
end GeoLabel
