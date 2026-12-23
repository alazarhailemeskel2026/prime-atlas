import MatrixLabelObserve
import MatrixLabelLoss

/-!
# The matrix frequency estimates

The test at an index is omitted below the prescribed threshold. At the
other active indices a marked scale uses one x test and an unmarked scale
uses a paired test. Every class, every pair of positions (including
omissions), every admissible residue and every weighted subfamily in a
window are covered by one common choice of frequencies.
-/

set_option autoImplicit false

universe u v
namespace MatrixLabel
open MatrixFreq Fourier Finset Real
open scoped Classical
noncomputable section

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {α : Type v}
  {s m L N cutoff : ℕ} {c u : ℝ}

def request (u : ℝ) (marked : ℕ → Prop) (l : ℕ) : Use :=
  if u ≤ (l:ℝ) then if marked (fourthCap l) then .single else .paired else .skip

def extra (s : ℕ) : ℝ :=
  ((rowChoices s:ℝ) * rowChoices s) * (2*weight^(s+2))^s

def overhead (s : ℕ) : ℝ := atomConstant s * extra s

def indexBits (s : ℕ) := logb 2 (overhead s)

def freqError (s : ℕ) (c : ℝ) := 2 + indexBits s + 3*c + 3*dropRate s c

theorem extra_one (s : ℕ) : 1 ≤ extra s := by
  have h : 0 < rowChoices s := by unfold rowChoices; positivity
  have ht : (1:ℝ) ≤ rowChoices s := by exact_mod_cast h
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht ht)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ weight_one)))

theorem overhead_one (s : ℕ) : 1 ≤ overhead s :=
  one_le_mul_of_one_le_of_one_le (atom_one s) (extra_one s)

theorem indexBits_nonneg (s : ℕ) : 0 ≤ indexBits s :=
  logb_nonneg (by norm_num) (overhead_one s)

theorem error_nonneg (s : ℕ) (hc : 0 ≤ c) : 0 ≤ freqError s c := by
  have := indexBits_nonneg s
  have hd := dropRate_nonneg s hc
  unfold freqError
  positivity

theorem indexBits_pow (s : ℕ) : (2:ℝ)^indexBits s = overhead s :=
  rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (overhead_one s))

namespace Schedule

variable (G : Schedule s c) (marked : ℕ → Prop)

theorem qBits_pow (j : ℕ) : (2:ℝ)^(G.qBits j) = ((G.scale j).Q:ℝ)^s :=
  costQ_pow (G.scale j) s

theorem fBits_pow (j : ℕ) : (2:ℝ)^(2*G.fBits j) = (((G.scale j).F:ℝ)^2)^s := by
  have hf : 0 < ((G.scale j).F:ℝ) := by exact_mod_cast (G.scale j).fpos
  rw [show 2*G.fBits j = G.fBits j * ((2:ℕ):ℝ) by push_cast; ring,
    rpow_mul_natCast (by norm_num)]
  rw [fBits,price,← logb_pow,rpow_logb (by norm_num) (by norm_num) (by positivity),
    pow_right_comm]

theorem local_price (j : ℕ) (u : ℝ) :
    let b := request u marked (j^4)
    (Use.count s b:ℝ) * Use.fee (G.atLevel (j^4)) s b ≤
      (2:ℝ)^(indexBits s - if u ≤ ((j^4:ℕ):ℝ) then G.bitsAt marked j else 0) := by
  dsimp only [request]
  rw [rpow_sub (by norm_num : (0:ℝ)<2),indexBits_pow,level_fourth,fourthCap_pow]

  by_cases hu : u ≤ ((j^4:ℕ):ℝ)
  · simp only [hu,if_true,bitsAt]
    by_cases h : marked j
    · simp only [h,if_true,add_zero,Use.count,Use.fee,feeX,Nat.cast_pow,Nat.cast_ofNat,
        qBits_pow,div_pow]
      rw [← mul_div_assoc,← mul_pow]
      have ho : atomConstant s ≤ overhead s :=
        le_mul_of_one_le_right (zero_le_one.trans (atom_one _)) (extra_one _)
      exact div_le_div_of_nonneg_right ho (by positivity)
    simp only [h,if_false,Use.count,Use.fee,feeX,feeY,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,rpow_add (by norm_num : (0:ℝ)<2),qBits_pow,fBits_pow]
    unfold overhead atomConstant extra
    rw [mul_pow,div_pow,div_pow]
    exact le_of_eq (by ring)
  simpa only [hu,if_false,Use.count,Use.fee,Nat.cast_one,one_mul,rpow_zero,div_one]
    using (overhead_one s)

theorem tests_price (m : ℕ) (u : ℝ) :
    G.trialPrice m (request u marked) ≤
      (2:ℝ)^((G.activeRoots m).card * indexBits s -
        ∑ j ∈ G.visible m u, G.bitsAt marked j) := by
  rw [trialPrice,active,prod_image fourth_inj.injOn]
  have hw := weight_pos
  apply (prod_le_prod _ (fun j _ => G.local_price marked j u)).trans_eq
  · rw [← rpow_sum_of_pos (by norm_num : (0:ℝ)<2),sum_sub_distrib,sum_const,nsmul_eq_mul,
      ← sum_filter,visible]
  · intro j _
    cases request u marked (j^4) <;> simp only [Use.count,Use.fee,feeX,feeY] <;> positivity

theorem tests_bits (h : Smooth s c m) (hcut : m ≤ cutoff)
    (hm : (cutoff:ℝ) ≤ m + slack m) (hu : 1 ≤ u) (hum : u ≤ m) :
    4*G.trialPrice m (request u marked) ≤
      (2:ℝ)^(-G.bits cutoff marked + freqError s c * (slack m+u)) := by
  apply (mul_le_mul_of_nonneg_left (G.tests_price marked m u)
    (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [show (4:ℝ) = 2^(2:ℝ) by norm_num,← rpow_add (by norm_num)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ := G.drop_bits h hcut hm hu hum marked
  have hn : ((G.activeRoots m).card:ℝ) ≤ slack m :=
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (G.prefix_count m))).trans h.cap_le
  have h₂ := mul_le_mul_of_nonneg_right hn (indexBits_nonneg s)
  have hu₀ := zero_le_one.trans hu
  have hm₀ := slack_nonneg m
  unfold freqError
  linarith [h.slack_big,mul_nonneg (indexBits_nonneg s) hu₀,
    mul_nonneg h.lo hm₀,mul_nonneg (dropRate_nonneg s h.lo) hu₀]

variable (hL : 0 < L) (ω : Fin L → MatrixProb.Draw σ (Fin N))
    (W : Window α m) (i i' : ℕ)

omit [DecidableEq σ] in
theorem request_observed
    (hx : ∀ a ∈ W.E, ∀ b ∈ W.E, ∀ j ∈ G.prefixRoots m, u ≤ ((j^4:ℕ):ℝ) →
      (atRoot hL ω (W.start a) W.d j).x (G.scale j) i =
        (atRoot hL ω (W.start b) W.d j).x (G.scale j) i)

    (hp : ∀ a ∈ W.E, ∀ b ∈ W.E, ∀ j ∈ G.prefixRoots m, u ≤ ((j^4:ℕ):ℝ) →
      ¬ marked j →
      let A := atRoot hL ω (W.start a) W.d j
      let B := atRoot hL ω (W.start b) W.d j
      A.z (G.scale j) i = B.z (G.scale j) i ∧
      A.x (G.scale j) i' = B.x (G.scale j) i' ∧
      A.z (G.scale j) i' = B.z (G.scale j) i')
    (hs : ∀ j ∈ G.activeRoots m, ¬ marked j → ∀ a ∈ W.E,
      let A := atRoot hL ω (W.start a) W.d j
      Separated (G.scale j) (A.x (G.scale j) i) (A.x (G.scale j) i')) :
    G.Observed hL ω W i i' (request u marked) := by
  have hc {j : ℕ} (he : request u marked (j^4) = .paired) :
      u ≤ ((j^4:ℕ):ℝ) ∧ ¬ marked j := by
    rw [request,fourthCap_pow] at he
    split at he
    · split at he
      · contradiction
      · exact ⟨‹_›,‹_›⟩
    contradiction
  constructor
  · intro l hl hu a ha b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    have hv : u ≤ ((j^4:ℕ):ℝ) := by
      by_contra h
      exact hu (by rw [request,if_neg h])
    rw [level_fourth]
    exact hx a ha b hb j (mem_filter.mp hj).1 hv
  · intro l hl hu a ha b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    rw [level_fourth]
    exact hp a ha b hb j (mem_filter.mp hj).1 (hc hu).1 (hc hu).2
  · intro l hl hu a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    rw [level_fourth]
    exact hs j hj (hc hu).2 a ha

/-- Pair estimates do not require either observed position to be nonomitted. -/
theorem pair_frequency (h : Smooth s c m) (hσ : Fintype.card σ = s)
    (hm : m < L) (hg : G.Uniform hL ω m) :
    PairControl.{u,v} G hL ω m (freqError s c) := by
  intro α W cutoff T k u marked hcut ht hk hT hu hum hmark i i' hi hobs D hD hd r hr
  have ho : G.Observed hL ω W i.val i'.val (request u marked) := by
    apply G.request_observed marked hL ω W i.val i'.val
    · intro a ha b hb j hj hju
      exact (Prod.mk.inj (hobs a ha b hb j hj hju).1).1
    · intro a ha b hb j hj hju _
      have h₁ := Prod.mk.inj (hobs a ha b hb j hj hju).1
      have h₂ := Prod.mk.inj (hobs a ha b hb j hj hju).2
      exact ⟨(Prod.mk.inj h₁.2).1,h₂.1,(Prod.mk.inj h₂.2).1⟩
    · intro j hj hclear a ha
      let A := atRoot hL ω (W.start a) W.d j
      have hq : m^100 < (G.scale j).Q := (G.active_iff.mp hj).2.2.2
      have hsize := (large_scale (G.scale j) (by have := h.large; omega : 2 ≤ m)
        hT (G.regular j).F_low hq).2
      have hn : (G.scale j).mark T k (A.x (G.scale j) 0) (A.h (G.scale j)) = none :=
        not_ne_iff.mp fun hn => hclear ((hmark j (mem_filter.mp hj).1 a ha).mp hn)
      have hv : A.Valid := MatrixProb.sample_valid _ _ _ _ _

      apply A.separation (G.scale j) hv (by omega) hsize hn
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (show i.val ≤ T by omega)
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (show i'.val ≤ T by omega)
      · intro he
        exact hi (Fin.ext (Int.ofNat_inj.mp he))
  apply (G.residue_bound hL ω W i.val i'.val (request u marked) h hσ hm hg ho
    hD hd r hr).trans
  exact div_le_div_of_nonneg_right (G.tests_bits marked h hcut ht hu hum)
    (Nat.cast_nonneg _)

theorem single_frequency (h : Smooth s c m) (hσ : Fintype.card σ = s)
    (hm : m < L) (hg : G.Uniform hL ω m) :
    SingleControl.{u,v} G hL ω m (freqError s c) := by
  intro α W cutoff u hcut ht hu hum i hx D hD hd r hr
  have ho : G.Observed hL ω W i i (request u (fun _ => True)) := by
    apply G.request_observed (fun _ => True) hL ω W i i hx
    · exact fun _ _ _ _ _ _ _ h => (h trivial).elim
    · exact fun _ _ h => (h trivial).elim
  have hprice := G.tests_bits (fun _ => True) h hcut ht hu hum
  rw [G.bits_all] at hprice
  apply (G.residue_bound hL ω W i i _ h hσ hm hg ho hD hd r hr).trans
  exact div_le_div_of_nonneg_right hprice (Nat.cast_nonneg _)

end Schedule

#print axioms Schedule.tests_bits
#print axioms Schedule.pair_frequency
#print axioms Schedule.single_frequency

end
end MatrixLabel
