import MonitorExpDefs

/-!
# Counting triggering prefixes

The mass cutoff in the main product does not contain the divisor
correction. If the correction is at most C·2^j bits, the through sum
bounds the number of triggering prefixes by a power of two with
exponent at most (1101+C) m^0.99. This estimate is uniform in the
incoming matrix exponent B and in the earlier history. It also
reserves the cost of all cubic lifts at the test stage.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section
namespace MonitorExp.Late

def throughExponent (B : ℝ) (m j : ℕ) :=
  B + (1 + 8 * (j:ℝ)) * r m + 8 * r m

def cutoff (B : ℝ) (m : ℕ) :=
  (2:ℝ) ^ (B - (m:ℝ) ^ (0.988:ℝ))

def prefixPower (C : ℝ) (m : ℕ) :=
  (1101 + C) * (m:ℝ) ^ (0.990:ℝ)

def classPower (C : ℝ) (m : ℕ) :=
  (1101 + 7*C) * (m:ℝ) ^ (0.994:ℝ)

def K (C : ℝ) := 1101 + 8*C

variable {m j i : ℕ} {B C : ℝ}

theorem stage_power {a : ℝ} (hm : 1 ≤ m)
    (hj : (j:ℝ) ≤ a * logb 2 m) : (2:ℝ)^j ≤ (m:ℝ)^a := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [← rpow_natCast,← le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
    (rpow_pos_of_pos hp _),logb_rpow_eq_mul_logb_of_pos hp]
  exact hj

/-- A fixed explicit majorant also covers the small integer cutoffs. -/
theorem overhead (hm : 1 ≤ m) (hj : (j:ℝ) ≤ 0.990 * logb 2 m) :
    (1 + 8 * (j:ℝ)) * r m + 8 * r m ≤ 1100 * (m:ℝ) ^ (0.990:ℝ) := by
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith only [h]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn := one_le_rpow hh (by norm_num : (0:ℝ) ≤ 0.015)
  have hd : logb 2 (m:ℝ) ≤ 134 * (m:ℝ)^(0.015:ℝ) := by
    rw [logb,div_le_iff₀ (by linarith only [hl] : (0:ℝ) < log 2)]
    have h₁ := log_le_rpow_div hp.le (by norm_num : (0:ℝ)<0.015)
    have h₂ := mul_le_mul_of_nonneg_left hl (rpow_nonneg hp.le (0.015:ℝ))
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.015)] at h₁
    linarith only [h₁,h₂,hn]
  have hu : 1 + 8 * (j:ℝ) + 8 ≤ 1100 * (m:ℝ) ^ (0.015:ℝ) := by
    linarith only [hj,hd,hn]
  have h := mul_le_mul_of_nonneg_right hu (rpow_nonneg hp.le (0.975:ℝ))
  rw [add_mul, mul_assoc (1100:ℝ), ← rpow_add hp,
    show (0.015:ℝ) + 0.975 = 0.990 by norm_num] at h
  exact h

theorem prefix_count {α : Type} (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hj : (j:ℝ) ≤ 0.990 * logb 2 m) {Y D : α → ℝ} {S : Finset α}
    (hd : ∀ w ∈ S, D w ≤ C * (2:ℝ)^j)
    (ht : ∀ w ∈ S, cutoff B m < Y w * (2:ℝ) ^ D w)
    (hy : (∑ w ∈ S, Y w) ≤ (2:ℝ) ^ throughExponent B m j) :
    (S.card:ℝ) ≤ (2:ℝ) ^ prefixPower C m := by
  let b := B - (m:ℝ) ^ (0.988:ℝ) - C * (2:ℝ)^j
  have h₁ (w : α) (hw : w ∈ S) : (2:ℝ) ^ b ≤ Y w := by
    apply le_trans (b := (2:ℝ) ^ (B - (m:ℝ) ^ (0.988:ℝ) - D w))
    · exact rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_left (hd w hw) _)
    rw [rpow_sub (by norm_num)]
    exact (div_le_iff₀ (by positivity)).mpr (ht w hw).le
  have hs := (sum_le_sum h₁).trans hy
  rw [sum_const,nsmul_eq_mul] at hs
  apply (mul_le_mul_iff_left₀ (show 0 < (2:ℝ)^b by positivity)).mp
  refine hs.trans ?_
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left (stage_power hm hj) hC
  have h₃ := rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : 1 ≤ (m:ℝ))
    (by norm_num : (0.988:ℝ) ≤ 0.990)
  unfold b prefixPower throughExponent
  linarith only [h₂,h₃,overhead hm hj]

theorem lift_price (hm : 1 ≤ m) (hC : 0 ≤ C) (hi : (i:ℝ) ≤ 0.994 * logb 2 m) :
    (2:ℝ) ^ prefixPower C m * (2:ℝ) ^ (6*C*(2:ℝ)^i) ≤ (2:ℝ) ^ classPower C m := by
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (stage_power hm hi) (show 0 ≤ 6*C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : 1 ≤ (m:ℝ))
      (by norm_num : (0.990:ℝ) ≤ 0.994)) (show 0 ≤ 1101 + C by positivity)
  unfold prefixPower classPower
  linarith only [h₁,h₂]

theorem family_price (hm : 1 ≤ m) (hC : 0 ≤ C) :
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)) * (2:ℝ) ^ classPower C m ≤
      (2:ℝ) ^ (K C * (m:ℝ) ^ (0.994:ℝ)) := by
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : 1 ≤ (m:ℝ))
      (by norm_num : (0.28:ℝ) ≤ 0.994)) hC
  unfold classPower K
  linarith only [h₁]

/-- Real-valued version of the counting bound for the fibers of a map.
An enlarged domain may be used when bounding each fiber. -/
theorem count_fibers {α β : Type} (f : α → β) (U S : Finset α) (T : Finset β)
    {d : ℝ} (hu : U ⊆ S) (ht : ∀ x ∈ U, f x ∈ T)
    (hf : ∀ y ∈ T, ((S.filter fun x => f x = y).card:ℝ) ≤ d) :
    (U.card:ℝ) ≤ T.card * d := by
  let g (y : β) := S.filter fun x => f x = y
  have sub : U ⊆ T.biUnion g := by
    intro x hx
    exact mem_biUnion.mpr ⟨f x,ht x hx,mem_filter.mpr ⟨hu hx,rfl⟩⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  exact h.trans ((sum_le_sum hf).trans_eq (by rw [sum_const,nsmul_eq_mul]))

#print axioms prefix_count
#print axioms lift_price
#print axioms family_price
#print axioms count_fibers
end MonitorExp.Late

/-!
# Late balance constraints, by class and by scale

A class fixes the length, orientation, triggering stage and slow data.
Only the support matters to a test on the raw signs. Two records giving
the same eligible support can therefore use a single test. Supports at
different scales retain their scale tags.
-/

namespace MonitorExp.Late

variable {V β γ : Type} [LinearOrder V] {p : ℝ → V → β} {m : ℕ} {C E : ℝ}

/-- The support requirements of each single test. -/
structure Fits (p : ℝ → V → β) (E : ℝ) (m : ℕ) (U : Finset V) : Prop where
  size : U.card ≤ m
  marker : (m:ℝ) ^ (0.998:ℝ) ≤ U.card + E * (m:ℝ) ^ (0.25:ℝ)
  block : ∀ v ∈ U, ∀ w ∈ U, p (2 * (m:ℝ) ^ (1.001:ℝ)) v = p (2 * (m:ℝ) ^ (1.001:ℝ)) w

/-- The complete family of supports arising from one class. -/
structure Packet (p : ℝ → V → β) (C E : ℝ) (m : ℕ) where
  tests : Finset (Finset V)
  fits : ∀ U ∈ tests, Fits p E m U
  count : ∀ v : V, ((tests.filter fun U => v ∈ U).card:ℝ) ≤ (2:ℝ) ^ classPower C m

/-- The union for fixed m, including all classes. -/
structure Slice (p : ℝ → V → β) (C E : ℝ) (m : ℕ) where
  tests : Finset (Finset V)
  fits : ∀ U ∈ tests, Fits p E m U
  count : ∀ v : V, ((tests.filter fun U => v ∈ U).card:ℝ) ≤
    (2:ℝ) ^ (K C * (m:ℝ) ^ (0.994:ℝ))

def emptySlice (p : ℝ → V → β) (C E : ℝ) (m : ℕ) : Slice p C E m where
  tests := ∅
  fits := by simp
  count := by
    intro v
    simp only [filter_empty,card_empty,Nat.cast_zero]
    positivity

theorem union_count (A : Finset γ) (R : γ → Packet p C E m) (hm : 1 ≤ m)
    (hC : 0 ≤ C) (ha : (A.card:ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ))) (v : V) :
    (((A.biUnion fun a => (R a).tests).filter fun U => v ∈ U).card:ℝ) ≤
      (2:ℝ) ^ (K C * (m:ℝ) ^ (0.994:ℝ)) := by
  let sets (a : γ) := (R a).tests.filter fun U => v ∈ U
  have sub : (A.biUnion fun a => (R a).tests).filter (fun U => v ∈ U) ⊆ A.biUnion sets := by
    intro U hU
    obtain ⟨h,hv⟩ := mem_filter.mp hU
    obtain ⟨a,ha',hu⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨a,ha',mem_filter.mpr ⟨hu,hv⟩⟩
  have h := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  apply h.trans
  refine (sum_le_sum (fun a _ => (R a).count v)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans (family_price hm hC)

def assemble (A : Finset γ) (R : γ → Packet p C E m) (hm : 1 ≤ m)
    (hC : 0 ≤ C) (ha : (A.card:ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ))) :
    Slice p C E m where
  tests := A.biUnion fun a => (R a).tests
  fits := by
    intro U hU
    obtain ⟨a,_,h⟩ := mem_biUnion.mp hU
    exact (R a).fits U h
  count := union_count A R hm hC ha

theorem mem_assemble {A : Finset γ} {R : γ → Packet p C E m} {hm : 1 ≤ m}
    {hC : 0 ≤ C} {ha : (A.card:ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ))}
    {U : Finset V} :
    U ∈ (assemble A R hm hC ha).tests ↔ ∃ a ∈ A, U ∈ (R a).tests := mem_biUnion

/-- Scales may have different class index types. Use an empty slice on
untested scales. -/
def collect (D : Finset ℕ) (S : ∀ m, Slice p C E m) : Finset (ℕ × Finset V) :=
  D.biUnion fun m => (S m).tests.image (Prod.mk m)

theorem mem_collect {D : Finset ℕ} {S : ∀ m, Slice p C E m} {j : ℕ × Finset V} :
    j ∈ collect D S ↔ j.1 ∈ D ∧ j.2 ∈ (S j.1).tests := by
  rcases j with ⟨m,U⟩
  simp [collect]

theorem collect_count (D : Finset ℕ) (S : ∀ m, Slice p C E m) (v : V) (m : ℕ) :
    ((((collect D S).filter fun a => v ∈ a.2).filter fun a => a.1 = m).card:ℝ) ≤
      (2:ℝ) ^ (K C * (m:ℝ) ^ (0.994:ℝ)) := by
  have sub : ((collect D S).filter fun a => v ∈ a.2).filter (fun a => a.1 = m) ⊆
      ((S m).tests.filter fun U => v ∈ U).image (Prod.mk m) := by
    rintro ⟨s,U⟩ h
    obtain ⟨h,hs⟩ := mem_filter.mp h
    change s = m at hs
    subst s
    obtain ⟨h,hv⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨U,mem_filter.mpr ⟨(mem_collect.mp h).2,hv⟩,rfl⟩
  exact ((Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans card_image_le)).trans
    ((S m).count v)

#print axioms union_count
#print axioms collect_count
end MonitorExp.Late
