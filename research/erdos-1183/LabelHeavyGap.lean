import ForcedWordBalance

/-!
# Repetitions at heavy positions

For a word of length at most T m the slow letter at any heavy
position repeats within a gap at most 2 T m^0.96 somewhere in the
word. The number of distinct slow letters on all heavy positions
is at most T m^0.96. Both facts hold at every positive m. These are
the length and alphabet inputs for the middle incidence estimate.
-/

set_option autoImplicit false
open Finset Real ForcedWord
open scoped Classical
noncomputable section

namespace LabelHeavy

variable {L : Type} {m x d k u : ℕ} {slow : ℕ → L} {T : ℝ}

/-- A separated set has a last point at distance at least the sum
of the lower bounds on its successive gaps from the origin. -/
private theorem last_large {s : Finset ℕ} {r : ℝ}
    (hs : s.Nonempty)
    (hg : ∀ i ∈ s, ∀ j ∈ s, i < j → r ≤ (j:ℝ) - i) :
    ∃ j ∈ s, ((s.card:ℝ) - 1) * r ≤ j := by
  induction s using Finset.induction_on_max with
  | h0 => simp at hs
  | step a s ha ih =>
    have hna : a ∉ s := fun h => lt_irrefl a (ha a h)
    refine ⟨a, mem_insert_self _ _, ?_⟩
    rw [card_insert_of_notMem hna, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp
    obtain ⟨j,hj,ht⟩ := ih hs' (fun i hi j hj =>
      hg i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    linarith only [ht, hg j (mem_insert_of_mem hj) a (mem_insert_self _ _) (ha j hj)]

private theorem exponents (hm : 0 < m) :
    (m:ℝ)^(4/100:ℝ) * (m:ℝ)^(0.96:ℝ) = m := by
  rw [← rpow_add (Nat.cast_pos.mpr hm), show (4/100:ℝ) + 0.96 = 1 by norm_num, rpow_one]

/-- The same close pair works through every geometric index. The
pair need not include the given position u. -/
theorem near_pair (hm : 0 < m) (ht : 0 < T) (hk : (k:ℝ) ≤ T*m)
    (hu : u ∈ heavy slow m x d k) :
    ∃ i j : ℕ, i < j ∧ j < k ∧ slow (x + i*d) = slow (x + j*d) ∧
      ((j-i:ℕ):ℝ) ≤ 2 * T * (m:ℝ)^(0.96:ℝ) := by
  let s := (range k).filter fun i => slow (x + i*d) = slow (x + u*d)
  have hs : (m:ℝ)^(4/100:ℝ) < s.card := (mem_filter.mp hu).2
  have h₁ : (1:ℝ) < s.card :=
    lt_of_le_of_lt (one_le_rpow (by exact_mod_cast (show 1 ≤ m from hm)) (by norm_num)) hs
  have h₂ : (2:ℝ) ≤ s.card := by
    have hi : 1 < s.card := by exact_mod_cast h₁
    exact_mod_cast (show 2 ≤ s.card from hi)
  have hp : s.Nonempty := ⟨u, mem_filter.mpr ⟨(mem_filter.mp hu).1, rfl⟩⟩
  let r := 2 * T * (m:ℝ)^(0.96:ℝ)
  by_contra hno
  have hg : ∀ i ∈ s, ∀ j ∈ s, i < j → r ≤ (j:ℝ) - i := by
    intro i hi j hj hij
    refine le_of_not_gt (fun h => hno ⟨i,j,hij,mem_range.mp (mem_filter.mp hj).1,
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm, ?_⟩)
    rw [Nat.cast_sub hij.le]
    exact h.le
  obtain ⟨j,hj,hl⟩ := last_large hp hg
  have hjk : (j:ℝ) < k := Nat.cast_lt.mpr (mem_range.mp (mem_filter.mp hj).1)
  have hq : (m:ℝ)^(4/100:ℝ) ≤ 2 * ((s.card:ℝ) - 1) := by linarith only [h₂,hs]
  have hlow : T * (m:ℝ) ≤ ((s.card:ℝ) - 1) * r := by
    calc
      _ = T * ((m:ℝ)^(4/100:ℝ) * (m:ℝ)^(0.96:ℝ)) := by rw [exponents hm]
      _ ≤ T * (2 * ((s.card:ℝ) - 1) * (m:ℝ)^(0.96:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by positivity)) ht.le
      _ = _ := by unfold r; ring
  exact (not_lt_of_ge (hk.trans (hlow.trans hl))) hjk

/-- Each represented heavy letter occupies more than m^0.04 sites,
and its full fiber in the word is disjoint from all others. -/
theorem heavy_card (hm : 0 < m) (hk : (k:ℝ) ≤ T*m) :
    (((heavy slow m x d k).image (fun i => slow (x + i*d))).card:ℝ) ≤
      T * (m:ℝ)^(0.96:ℝ) := by
  let f := fun i : ℕ => slow (x + i*d)
  let s := (heavy slow m x d k).image f
  have hf (a : L) (ha : a ∈ s) :
      (m:ℝ)^(4/100:ℝ) ≤ (((range k).filter fun i => f i = a).card:ℝ) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2.le
  have hsum : (s.card:ℝ) * (m:ℝ)^(4/100:ℝ) ≤ k := by
    calc
      _ = ∑ _a ∈ s, (m:ℝ)^(4/100:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ s, (((range k).filter fun i => f i = a).card:ℝ) := sum_le_sum hf
      _ ≤ k := by
        rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter (range k) s f]
        exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range k).le)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (m:ℝ)^(4/100:ℝ))
  rw [mul_assoc T, mul_comm ((m:ℝ)^(0.96:ℝ)), exponents hm]
  exact hsum.trans hk

/-- Once the ordered slow word is fixed the heavy subset is fixed.
This removes any separate charge for the positions in an event. -/
theorem heavy_congr {y e : ℕ}
    (h : ∀ i < k, slow (x + i*d) = slow (y + i*e)) :
    heavy slow m x d k = heavy slow m y e k := by
  apply filter_congr
  intro j hj
  have he : ((range k).filter fun i => slow (x + i*d) = slow (x + j*d)) =
      ((range k).filter fun i => slow (y + i*e) = slow (y + j*e)) := by
    apply filter_congr
    intro i hi
    rw [h i (mem_range.mp hi), h j (mem_range.mp hj)]
  rw [he]

theorem middle_length {c : Config} (hk : c.Middle m k) : (k:ℝ) ≤ m := by
  linarith only [hk.2, mul_le_mul_of_nonneg_right c.α_le (Nat.cast_nonneg m)]

#print axioms near_pair
#print axioms heavy_card
#print axioms heavy_congr
#print axioms middle_length

end LabelHeavy
