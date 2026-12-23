import PredictableSignsLocal
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting grid numerators at one difference of starts

The frequency denominator is H P N, where H is the rounding step,
P is the number of bins and there are N possible numerators. For every
difference r between H P and H N, at most 16 N / P numerators make
r times the frequency close enough to an integer to allow a collision.
The proof counts integers and then counts numerators at each integer.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset
open scoped Classical

variable {H P N r j z : ℕ}

def Close (H P N r j z : ℕ) : Prop :=
  r * j ≤ z * (H * P * N) + 2 * (H * N) ∧
  z * (H * P * N) ≤ r * j + 2 * (H * N)

def Near (H P N r j : ℕ) : Prop := ∃ z, Close H P N r j z

def numerators (H P N r : ℕ) := (range N).filter (Near H P N r)

theorem mem_numerators : j ∈ numerators H P N r ↔ j < N ∧ Near H P N r j := by
  rw [numerators,mem_filter,mem_range]

def fibre (H P N r z : ℕ) := (range N).filter (fun j => Close H P N r j z)

theorem close_index (hH : 0 < H) (hP : 2 ≤ P) (hj : j < N)
    (h : Close H P N r j z) : z < r / (H * P) + 2 := by
  have hp : 0 < H * P := Nat.mul_pos hH (by omega)
  have hn := Nat.zero_lt_of_lt hj
  have hsmall : 2 * (H * N) ≤ H * P * N := by
    rw [← mul_assoc,mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
  have h₁ : (z * (H * P)) * N ≤ (r + H * P) * N := by
    rw [mul_assoc,add_mul]
    exact h.2.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hj.le) hsmall)
  have h₂ := Nat.le_of_mul_le_mul_right h₁ hn
  have h₃ := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (r / (H * P)))
  have h₄ : z * (H * P) < (r / (H * P) + 2) * (H * P) := by
    rw [show r/(H*P) + 2 = (r/(H*P) + 1) + 1 by omega,add_mul,one_mul]
    exact h₂.trans_lt (Nat.add_lt_add_right h₃ _)
  exact Nat.lt_of_mul_lt_mul_right h₄

theorem fibre_bound (H P N r z : ℕ) (hr : r ≤ H * N) :
    (fibre H P N r z).card * r ≤ 5 * (H * N) := by
  let F := fibre H P N r z
  by_cases hn : F.Nonempty
  · let a := F.min' hn
    let b := F.max' hn
    have ha : a ∈ F := min'_mem F hn
    have hb : b ∈ F := max'_mem F hn
    have h₁ := (show Close H P N r a z from (mem_filter.mp ha).2).2
    have h₂ := (show Close H P N r b z from (mem_filter.mp hb).2).1
    have hsub : F ⊆ Icc a b :=
      fun _ hj => mem_Icc.mpr ⟨min'_le _ _ hj,le_max' _ _ hj⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hab : a ≤ b := min'_le _ _ hb
    have hmul := Nat.mul_le_mul_left r (show F.card + a ≤ b + 1 by omega)
    rw [mul_add,mul_add,mul_one,mul_comm r F.card] at hmul
    change F.card * r ≤ _
    omega
  · have he := not_nonempty_iff_eq_empty.mp hn
    change F.card * r ≤ _
    simp [he]

theorem numerator_count (hH : 0 < H) (hP : 2 ≤ P)
    (hl : H * P ≤ r) (hr : r ≤ H * N) :
    (numerators H P N r).card * P ≤ 16 * N := by
  let Z := range (r / (H * P) + 2)
  have hsub : numerators H P N r ⊆ Z.biUnion (fibre H P N r) := by
    intro j hj
    obtain ⟨hj, z, hz⟩ := mem_numerators.mp hj
    exact mem_biUnion.mpr ⟨z,mem_range.mpr (close_index hH hP hj hz),
      mem_filter.mpr ⟨mem_range.mpr hj,hz⟩⟩
  have hcnt : (numerators H P N r).card * r ≤ Z.card * (5 * (H * N)) := by
    calc
      _ ≤ (∑ z ∈ Z, (fibre H P N r z).card) * r :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ z ∈ Z, (fibre H P N r z).card * r := sum_mul _ _ _
      _ ≤ ∑ _z ∈ Z, 5 * (H * N) := sum_le_sum (fun z _ => fibre_bound _ _ _ _ z hr)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hz : Z.card * (H * P) ≤ 3 * r := by
    rw [show Z.card = r / (H*P) + 2 from card_range _,add_mul]
    have h := Nat.div_mul_le_self r (H * P)
    omega
  have pos : 0 < r := (Nat.mul_pos hH (show 0 < P by omega)).trans_le hl
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = ((numerators H P N r).card * r) * P := by ring
    _ ≤ Z.card * (5 * (H * N)) * P := Nat.mul_le_mul_right _ hcnt
    _ = Z.card * (H * P) * (5 * N) := by ring
    _ ≤ (3 * r) * (5 * N) := Nat.mul_le_mul_right _ hz
    _ = (15 * N) * r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem fin_numerator_count (hH : 0 < H) (hP : 2 ≤ P)
    (hl : H * P ≤ r) (hr : r ≤ H * N) :
    (univ.filter (fun j : Fin N => Near H P N r j.val)).card * P ≤ 16 * N := by
  apply le_trans _ (numerator_count hH hP hl hr)
  apply Nat.mul_le_mul_right
  apply card_le_card_of_injOn Fin.val
  · exact fun j hj => mem_numerators.mpr ⟨j.isLt,(mem_filter.mp hj).2⟩
  · exact Fin.val_injective.injOn

#print axioms close_index
#print axioms fibre_bound
#print axioms numerator_count
#print axioms fin_numerator_count

end SentinelGrid
