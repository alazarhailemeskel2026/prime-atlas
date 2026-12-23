import MaskInductionBase
import MaskInductionNumbers
import WeightedLevelInterval

/-!
# Low-activity levels

A chain of all ordinary levels gives distinct available ranks. At a
level with fewer than K active atoms there are at most 2^K ideals.
The resulting bound on the combined size holds for each admissible
candidate, including one selected after the signs have been observed.
Its expectation uses only the one-rank cylinder probability.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel
open scoped Classical
noncomputable section

namespace MaskInduction

def few (H : Candidate) (K : ℕ) : Finset (Finset H.carrier) :=
  (WeightedPoset.ideals H.carrier).filter (fun I => (U H.carrier I.card).card < K)

def many (H : Candidate) (K : ℕ) : Finset (Finset H.carrier) :=
  (WeightedPoset.ideals H.carrier).filter (fun I => K ≤ (U H.carrier I.card).card)

def hits (I : Window) (T : Finset ℤ) (b : Bool) (w : Signs) : Finset ℤ :=
  I.points.filter (masked T b w)

theorem size_split (H : Candidate) (K : ℕ) :
    H.size = (few H K).card + (many H K).card := by
  simpa only [few, many, Candidate.size, not_lt] using
    (filter_card_add_filter_neg_card_eq_card (s := WeightedPoset.ideals H.carrier)
      (fun I => (U H.carrier I.card).card < K)).symm

variable {I : Window} {H : Candidate} {b : Bool} {w : Signs} {T : Finset ℤ}

theorem level_hits (h : H.Admissible I.l I.n (masked T b w)) :
    Fintype.card H.carrier + 1 ≤ (hits I T b w).card := by
  obtain ⟨S, hs⟩ := WeightedPoset.maximal_exists H.carrier
  rw [← hs.size]
  apply card_le_card_of_injOn H.rank
  · intro J hj
    obtain ⟨hl, hu, hm⟩ := h J (hs.1.1 hj)
    exact mem_filter.mpr ⟨Window.mem_points.mpr ⟨hl, hu⟩, hm⟩
  · intro J hj L hl he
    apply hs.unique hj hl
    rcases lt_trichotomy J.card L.card with hlt | heq | hlt
    · exact (hs.increasing H.weight H.positive H.shift hj hl hlt).ne he |>.elim
    · exact heq
    · exact (hs.increasing H.weight H.positive H.shift hl hj hlt).ne he.symm |>.elim

theorem few_bound (h : H.Admissible I.l I.n (masked T b w)) (K : ℕ) :
    (few H K).card ≤ 2 ^ K * (hits I T b w).card := by
  let S := range (Fintype.card H.carrier + 1)
  have hmap : (few H K).toSet.MapsTo Finset.card S :=
    fun J _ => mem_range.mpr (Nat.lt_succ_of_le J.card_le_univ)
  have hb (t : ℕ) (ht : t ∈ S) :
      ((few H K).filter (fun J => J.card = t)).card ≤ 2 ^ K := by
    let D := (few H K).filter (fun J => J.card = t)
    rcases D.eq_empty_or_nonempty with he | ⟨J, hj⟩
    · exact (card_eq_zero.mpr he).le.trans (Nat.zero_le _)
    obtain ⟨hf, he⟩ := mem_filter.mp hj
    have hx : (U H.carrier t).card < K := he ▸ (mem_filter.mp hf).2
    have hsub : D ⊆ level H.carrier t := by
      intro L hl
      obtain ⟨hL, heL⟩ := mem_filter.mp hl
      exact mem_level.mpr ⟨(mem_filter.mp hL).1, heL⟩
    have ht' : t ≤ Fintype.card H.carrier := Nat.le_of_lt_succ (mem_range.mp ht)
    calc
      _ ≤ (level H.carrier t).card := card_le_card hsub
      _ ≤ (WeightedPoset.ideals (U H.carrier t)).card := level_card_le ht'
      _ ≤ Fintype.card (Finset ↥(U H.carrier t)) := card_le_univ _
      _ ≤ 2 ^ K := by
        rw [Fintype.card_finset, Fintype.card_coe]
        exact Nat.pow_le_pow_right (by decide) hx.le
  rw [card_eq_sum_card_fiberwise hmap]
  apply (sum_le_sum hb).trans
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ ((card_range _).le.trans (level_hits h))

theorem hits_mean {θ : Params} {P : Profile} (hp : ∀ x, θ.p ≤ P x ∧ P x ≤ 1-θ.p)
    (I : Window) (T : Finset ℤ) (b : Bool) :
    siteMean P (maskSites T I.l I.n) (fun w => ((hits I T b w).card : ℝ)) ≤
      I.n * decay (sigma θ) T.card := by
  have he (w : Signs) : ((hits I T b w).card : ℝ) =
      ∑ x ∈ I.points, if masked T b w x then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [he]
  rw [siteMean_sum]
  calc
    _ ≤ ∑ _ ∈ I.points, decay (sigma θ) T.card := by
      apply sum_le_sum
      intro x hx
      rw [masked_probability P T b hx]
      apply le_trans _ (q_le_decay θ T.card)
      rw [← prod_const]
      apply prod_le_prod
      · intro t _
        have hh := hp (x+t)
        have hh' := θ.p_pos
        cases b <;> simp [colorProb] <;> linarith
      · intro t _
        have hh := hp (x+t)
        cases b <;> simp [colorProb] <;> linarith
    _ = _ := by rw [sum_const, nsmul_eq_mul, Window.card_points]

#print axioms few_bound
#print axioms hits_mean
end MaskInduction
