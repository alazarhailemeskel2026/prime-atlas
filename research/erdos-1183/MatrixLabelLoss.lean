import MatrixLabelActive

/-!
# Price of the discarded scales

The price lost between the full class budget and the retained tests is
bounded by an explicit multiple of m^(3/4) plus a term linear in the
observation threshold. This holds simultaneously for every set of marks,
without a restriction on the omitted positions.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset Real
open scoped Classical
noncomputable section

variable {s m cutoff : ℕ} {c u : ℝ}

def dropRate (s : ℕ) (c : ℝ) :=
  (3*c+2*s) + (c*(1+margin s) + 2*(5*c+2*s)) + (s:ℝ)*100

theorem dropRate_nonneg (s : ℕ) (hc : 0 ≤ c) : 0 ≤ dropRate s c := by
  have := zero_le_one.trans (margin_one s)
  unfold dropRate
  positivity

namespace Schedule
variable (G : Schedule s c)

def visible (m : ℕ) (u : ℝ) : Finset ℕ :=
  (G.activeRoots m).filter fun j => u ≤ ((j^4:ℕ):ℝ)

private def lowRoots (cutoff : ℕ) (u : ℝ) : Finset ℕ :=
  (G.prefixRoots cutoff).filter fun j => ((j^4:ℕ):ℝ) < u

private def highRoots (m cutoff : ℕ) : Finset ℕ :=
  (G.prefixRoots cutoff).filter fun j => (m:ℝ)-margin s * slack m < ((j^4:ℕ):ℝ)

private def smallRoots (m : ℕ) : Finset ℕ :=
  (G.prefixRoots m).filter fun j => (G.scale j).Q ≤ m^100

theorem visible_sub (hcut : m ≤ cutoff) (u : ℝ) :
    G.visible m u ⊆ G.prefixRoots cutoff := by
  intro j hj
  obtain ⟨h₁,h₂,_⟩ := G.active_iff.mp (mem_filter.mp hj).1
  exact G.prefixRoots_iff.mpr ⟨h₁,h₂.trans hcut⟩

private theorem dropped_sub (m cutoff : ℕ) (u : ℝ) :
    G.prefixRoots cutoff \ G.visible m u ⊆
      (G.lowRoots cutoff u ∪ G.highRoots m cutoff) ∪ G.smallRoots m := by
  intro j hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  by_cases hu : ((j^4:ℕ):ℝ) < u
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,hu⟩))
  by_cases hv : (m:ℝ)-margin s * slack m < ((j^4:ℕ):ℝ)
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,hv⟩))
  have hc : ((j^4:ℕ):ℝ)+margin s * slack m ≤ m := by linarith
  have hm : j^4 ≤ m := by
    have he : ((j^4:ℕ):ℝ) ≤ m := by
      linarith [mul_nonneg (zero_le_one.trans (margin_one s)) (slack_nonneg m)]
    exact_mod_cast he
  have hp := (G.prefixRoots_iff.mp hj).1
  apply mem_union_right
  refine mem_filter.mpr ⟨G.prefixRoots_iff.mpr ⟨hp,hm⟩,le_of_not_gt ?_⟩
  exact fun hq => hn (mem_filter.mpr ⟨G.active_iff.mpr ⟨hp,hm,hc,hq⟩,le_of_not_gt hu⟩)

private theorem low_price (h : Smooth s c m) (cutoff : ℕ) (hu : 1 ≤ u) (hum : u ≤ m) :
    ∑ j ∈ G.lowRoots cutoff u, G.qBits j ≤ c*u + (3*c+2*s)*slack m := by
  have h₁ (j : ℕ) (hj : j ∈ G.lowRoots cutoff u) :
      G.first ≤ j ∧ (j:ℝ)^4 ≤ u := by
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    exact ⟨(G.prefixRoots_iff.mp hj).1,by exact_mod_cast hb.le⟩

  apply ((G.qProfile h.side h.lo).sum_le hu h₁).trans
  have hc := h.lo
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans hu) hum (by norm_num)) (by positivity))

private theorem high_price (h : Smooth s c m) (hcut : m ≤ cutoff)
    (hm : (cutoff:ℝ) ≤ m + slack m) :
    ∑ j ∈ G.highRoots m cutoff, G.qBits j ≤
      (c*(1+margin s) + 2*(5*c+2*s))*slack m := by
  have h₁ : 1 ≤ (cutoff:ℝ) := by
    exact_mod_cast (show 1 ≤ cutoff by have := h.large; omega)
  have h₂ : (m:ℝ)-margin s * slack m ≤ cutoff := by
    linarith [show (m:ℝ) ≤ cutoff by exact_mod_cast hcut,
      mul_nonneg (zero_le_one.trans (margin_one s)) (slack_nonneg m)]
  have h₃ (j : ℕ) (hj : j ∈ G.highRoots m cutoff) :
      G.first ≤ j ∧ (m:ℝ)-margin s * slack m ≤ (j:ℝ)^4 ∧ (j:ℝ)^4 ≤ cutoff := by
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := G.prefixRoots_iff.mp hj
    exact ⟨hk,by exact_mod_cast hb.le,by exact_mod_cast hk'⟩
  apply ((G.qProfile h.side h.lo).slice h₁ h₂ h₃).trans
  have h₄ : (cutoff:ℝ)^(3/4:ℝ) ≤ 2*slack m := by
    have hh : (cutoff:ℝ) ≤ 2*m := by linarith [h.slack_le]
    apply (rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 3/4)).trans
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]

    apply mul_le_mul_of_nonneg_right _ (slack_nonneg m)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have hc := h.lo
  linarith [mul_le_mul_of_nonneg_left hm hc,
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 5*c+2*(s:ℝ))]

private theorem small_price (h : Smooth s c m) :
    ∑ j ∈ G.smallRoots m, G.qBits j ≤ (s:ℝ)*100*slack m := by
  let n := fourthCap m
  have hc : (G.smallRoots m).card ≤ n :=
    (card_filter_le _ _).trans (G.prefix_count m)
  have hl (j : ℕ) (hj : j ∈ G.smallRoots m) :
      G.qBits j ≤ (s:ℝ)*100*n := by
    have hp : 0 < ((G.scale j).Q:ℝ) := by exact_mod_cast (G.scale j).qpos
    have hh := (mem_filter.mp hj).2
    have hq : ((G.scale j).Q:ℝ) ≤ (m:ℝ)^100 := by exact_mod_cast hh
    have hs := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp hq
    rw [logb_pow] at hs
    push_cast at hs
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
    exact hs.trans (mul_le_mul_of_nonneg_left h.log_le (by norm_num))
  apply (sum_le_sum hl).trans
  rw [sum_const,nsmul_eq_mul]
  have hc' : ((G.smallRoots m).card:ℝ)*n ≤ slack m := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)).trans
    rw [← sq]
    exact h.cap_square

  linarith [mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ (s:ℝ)*100)]

private theorem q_union (A B : Finset ℕ) :
    ∑ j ∈ A ∪ B, G.qBits j ≤ ∑ j ∈ A, G.qBits j + ∑ j ∈ B, G.qBits j := by
  have ht : (∑ j ∈ A ∪ B, G.qBits j) + ∑ j ∈ A ∩ B, G.qBits j =
      (∑ j ∈ A, G.qBits j) + ∑ j ∈ B, G.qBits j := sum_union_inter
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => G.qnonneg _)).trans_eq ht

theorem drop_price (h : Smooth s c m) (hcut : m ≤ cutoff)
    (hm : (cutoff:ℝ) ≤ m + slack m) (hu : 1 ≤ u) (hum : u ≤ m) :
    ∑ j ∈ G.prefixRoots cutoff \ G.visible m u, G.qBits j ≤
      c*u + dropRate s c * slack m := by
  apply (sum_le_sum_of_subset_of_nonneg (G.dropped_sub m cutoff u)
    (fun _ _ _ => G.qnonneg _)).trans
  apply (G.q_union _ _).trans
  apply (add_le_add ((G.q_union _ _).trans
    (add_le_add (G.low_price h cutoff hu hum) (G.high_price h hcut hm)))
      (G.small_price h)).trans_eq
  unfold dropRate
  ring

theorem drop_bits (h : Smooth s c m) (hcut : m ≤ cutoff)
    (hm : (cutoff:ℝ) ≤ m + slack m) (hu : 1 ≤ u) (hum : u ≤ m)
    (marked : ℕ → Prop) :
    G.bits cutoff marked - ∑ j ∈ G.visible m u, G.bitsAt marked j ≤
      3*(c*u + dropRate s c * slack m) := by
  have h₁ := G.visible_sub hcut u
  rw [bits,← sum_sdiff h₁,add_sub_cancel_right]

  apply (sum_le_sum (fun j _ => (G.bits_bounds marked j).2)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (G.drop_price h hcut hm hu hum) (by norm_num)

end Schedule

#print axioms Schedule.drop_price
#print axioms Schedule.drop_bits

end
end MatrixLabel
