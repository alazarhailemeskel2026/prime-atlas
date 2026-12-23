import ShortFactorReserve
import Mathlib.Data.Nat.Find

/-!
# An explicit progression in a sum of finite sets

Let m be the number of distinct sums and h bound the number of nonzero
entries in each factor. If t is positive and m ≤ t⁴, the sum contains
a progression of positive step and length L satisfying

    1 + ∑ (|Eᵢ| − 1) ≤ L + 2 h t³.

The proof applies the finite supply estimate to reservations of t²
copies per value. The largest value of each remaining factor in gcd
units is at least its number of nonzero entries. Its two endpoints
therefore suffice to extend the progression by that many terms.
-/

set_option autoImplicit false
namespace ShortFactor
open Finset
open scoped Pointwise
open WeightedReservoir (sums)
variable {ι : Type*} {I J : Finset ι} {E : ι → Finset ℕ}

/-- Total number of positive entries across the factors. -/
def excess (I : Finset ι) (E : ι → Finset ℕ) : ℕ :=
  ∑ i ∈ I, ((E i).card - 1)

/-- The largest available endpoint in gcd units. -/
theorem endpoint {W A : Finset ℕ} (hw : W.Nonempty) (hz : 0 ∈ A)
    (h : ∀ v ∈ A, 0 < v → v ∈ W) :
    ∃ k : ℕ, A.card - 1 ≤ k ∧ k ≤ W.max' hw / W.gcd id ∧ W.gcd id * k ∈ A := by
  let g := W.gcd id
  have hne : A.Nonempty := ⟨0,hz⟩
  let v := A.max' hne
  have hv : v ∈ A := max'_mem _ _
  have hd (x : ℕ) (hx : x ∈ A) : g * (x/g) = x := by
    apply Nat.mul_div_cancel'
    by_cases h0 : x = 0
    · rw [h0]; exact dvd_zero _
    · exact gcd_dvd (f := id) (h x hx (Nat.pos_of_ne_zero h0))
  refine ⟨v/g, ?_, ?_, by change g * (v/g) ∈ A; rwa [hd _ hv]⟩
  · have hc : A.card ≤ (range (v/g+1)).card := by
      apply card_le_card_of_injOn (fun x => x / g)
      · intro x hx
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (A.le_max' _ hx)))
      · intro x hx y hy he
        exact (hd x hx).symm.trans ((congrArg (g * ·) he).trans (hd y hy))
    rw [card_range] at hc
    exact (Nat.sub_le_sub_right hc 1).trans (Nat.add_sub_cancel (v/g) 1).le
  · apply Nat.div_le_div_right
    by_cases h0 : v = 0
    · exact h0.le.trans (Nat.zero_le _)
    · exact le_max' _ _ (h v hv (Nat.pos_of_ne_zero h0))

/-- Translate the available reservoir with all endpoint choices in J. -/
theorem extend (hi : J ⊆ I) (hz : ∀ i ∈ I, 0 ∈ E i) {R : ℕ}
    {W : Finset ℕ} (hpos : ∀ v ∈ W, 0 < v)
    (hpal : ∀ i ∈ J, ∀ v ∈ E i, 0 < v → v ∈ W)
    (hs : ∀ a ∈ sums W R, ∀ b ∈ ∑ i ∈ J, E i, a+b ∈ ∑ i ∈ I, E i)
    (ht : (∑ i ∈ I, E i).card < (R+1)^2) :
    ∃ a d : ℕ, 0 < d ∧ ∀ j ≤ excess J E, a + j*d ∈ ∑ i ∈ I, E i := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hw
  · have hu : excess J E = 0 := by
      apply sum_eq_zero
      intro i hj
      have he : E i ⊆ {0} := by
        intro v hv
        apply mem_singleton.mpr
        by_contra h
        exact notMem_empty _ (hpal i hj v hv (Nat.pos_of_ne_zero h))
      have hc := card_le_card he
      rw [card_singleton] at hc
      omega
    refine ⟨0,1,by decide,?_⟩
    intro j hj
    rw [hu] at hj
    rw [Nat.eq_zero_of_le_zero hj, zero_mul, add_zero]
    exact zero_sum hz
  · let g := W.gcd id
    let b := W.max' hw / g
    have hsub : sums W R ⊆ ∑ i ∈ I, E i := by
      intro a ha
      simpa only [add_zero] using hs a ha 0 (zero_sum (I := J) (E := E) (fun i h => hz i (hi h)))
    obtain ⟨hg, hb, _, hc, hres⟩ := WeightedReservoir.reservoir W R hw hpos
    obtain ⟨hbr, _, _⟩ := WeightedReservoir.force_dense (hc.trans (card_le_card hsub)) ht
    have hlen : (b-1)^2 + b ≤ R*b+1 := WeightedReservoir.bridge hb hbr
    have hh : (b-1)^2 ≤ R*b := by change 0 < b at hb; omega
    choose! f hf using fun i (h : i ∈ J) => endpoint hw (hz i (hi h)) (hpal i h)
    have ha : excess J E ≤ ∑ i ∈ J, f i := sum_le_sum (fun i h => (hf i h).1)
    have hcov (i : ι) (h : i ∈ J) : (b-1)^2 + f i ≤ R*b+1 :=
      (Nat.add_le_add_left (hf i h).2.1 _).trans hlen
    refine ⟨g*((b-1)^2), g, hg, ?_⟩
    intro j hj
    obtain ⟨K, hk, y, hy, hy', he⟩ :=
      WeightedReservoir.endpoint_cover J f _ _ hcov ((b-1)^2 + j)
        (Nat.le_add_right _ _) (Nat.add_le_add hh (hj.trans ha))
    have hleft : g*y ∈ sums W R := hres ((Nat.sub_le _ _).trans hbr)
      (mem_image_of_mem _ (mem_Icc.mpr ⟨hy,hy'⟩))
    have hright : g * (∑ i ∈ K, f i) ∈ ∑ i ∈ J, E i := by
      rw [mul_sum]
      exact support_mono (fun i h => hz i (hi h)) hk
        (select_sum (fun i => g * f i) (fun i h => (hf i (hk h)).2.2))
    rw [Nat.mul_comm j g, ← Nat.mul_add, he, Nat.mul_add]
    exact hs _ hleft _ hright

/-- Charge at most h units to each deleted factor. -/
theorem cost {h : ℕ} (hi : J ⊆ I) (hh : ∀ i ∈ I, (E i).card - 1 ≤ h) :
    excess I E ≤ excess J E + (I.card - J.card) * h := by
  classical
  have hc := sum_le_sum (s := I \ J)
    (f := fun i => (E i).card-1) (g := fun _ => h)
    (fun i h' => hh i (mem_sdiff.mp h').1)
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hi] at hc
  unfold excess
  rw [← sum_sdiff hi (f := fun i => (E i).card-1), add_comm]
  exact Nat.add_le_add_left hc _

/-- The finite bound with a free choice of t and R. -/
theorem explicit_bound (hz : ∀ i ∈ I, 0 ∈ E i)
    {h : ℕ} (hh : ∀ i ∈ I, (E i).card - 1 ≤ h)
    {t R : ℕ} (ht : 0 < t) (hm : (∑ i ∈ I, E i).card < (R+1)^2) :
    ∃ a d L : ℕ, 0 < d ∧ (∀ j < L, a + j*d ∈ ∑ i ∈ I, E i) ∧
      excess I E + 1 ≤ L + ((∑ i ∈ I, E i).card / t + t * R) * h := by
  obtain ⟨J,hj,W,_,hpos,hc,hpal,hs⟩ := select_factors hz R ht
  obtain ⟨a,d,hd,ha⟩ := extend hj hz hpos hpal hs hm
  refine ⟨a,d,excess J E + 1,hd,fun j h => ha j (Nat.le_of_lt_succ h),?_⟩
  have hcost := cost hj hh
  have := Nat.mul_le_mul_right h hc
  omega

/-- Balance the two losses with R = t² and t bounding the fourth root
of the number of distinct sums. -/
theorem fourth (hz : ∀ i ∈ I, 0 ∈ E i)
    {h : ℕ} (hh : ∀ i ∈ I, (E i).card - 1 ≤ h)
    {t : ℕ} (ht : 0 < t) (hm : (∑ i ∈ I, E i).card ≤ t^4) :
    ∃ a d L : ℕ, 0 < d ∧ (∀ j < L, a + j*d ∈ ∑ i ∈ I, E i) ∧
      excess I E + 1 ≤ L + 2*h*t^3 := by
  have hr : (∑ i ∈ I, E i).card < (t^2+1)^2 := by
    calc
      _ ≤ t^4 := hm
      _ = (t^2)^2 := by ring
      _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  obtain ⟨a,d,L,hd,ha,hc⟩ := explicit_bound hz hh ht hr
  refine ⟨a,d,L,hd,ha,hc.trans (Nat.add_le_add_left ?_ L)⟩
  have hdiv : (∑ i ∈ I, E i).card / t ≤ t^3 := by
    have := Nat.div_le_div_right hm (c := t)
    rwa [show t^4 = t^3*t by ring, Nat.mul_div_cancel _ ht] at this
  calc
    _ ≤ (t^3 + t*t^2)*h := Nat.mul_le_mul_right h (Nat.add_le_add_right hdiv _)
    _ = _ := by ring

theorem fourth_root {m : ℕ} (hm : 0 < m) :
    ∃ t : ℕ, 0 < t ∧ m ≤ t^4 ∧ t^4 ≤ 16*m := by
  have ex : ∃ t : ℕ, m ≤ t^4 := by
    refine ⟨m, ?_⟩
    simpa only [pow_one] using Nat.pow_le_pow_right hm (show 1 ≤ 4 by decide)
  let t := Nat.find ex
  have h : m ≤ t^4 := Nat.find_spec ex
  have ht : 0 < t := by
    by_contra hn
    rw [Nat.eq_zero_of_le_zero (le_of_not_gt hn), zero_pow (by decide)] at h
    omega
  refine ⟨t, ht, h, ?_⟩
  by_cases h1 : t = 1
  · rw [h1, one_pow]
    omega
  have hp : (t-1)^4 < m := lt_of_not_ge (Nat.find_min ex (show t-1 < t by omega))
  calc
    t^4 ≤ (2*(t-1))^4 := Nat.pow_le_pow_left (by omega) _
    _ = 16*(t-1)^4 := by ring
    _ ≤ 16*m := Nat.mul_le_mul_left _ hp.le

/-- No bound on the index count or the magnitudes of the weights is
needed in this integer form of the progression lemma. -/
theorem finite_progression (hz : ∀ i ∈ I, 0 ∈ E i)
    {h : ℕ} (hh : ∀ i ∈ I, (E i).card - 1 ≤ h) :
    ∃ a d L t : ℕ, 0 < d ∧ (∀ j < L, a + j*d ∈ ∑ i ∈ I, E i) ∧
      0 < t ∧ (∑ i ∈ I, E i).card ≤ t^4 ∧ t^4 ≤ 16*(∑ i ∈ I, E i).card ∧
      excess I E + 1 ≤ L + 2*h*t^3 := by
  obtain ⟨t,ht,hm,hb⟩ := fourth_root (card_pos.mpr ⟨0,zero_sum hz⟩)
  obtain ⟨a,d,L,hd,ha,hl⟩ := fourth hz hh ht hm
  exact ⟨a,d,L,t,hd,ha,ht,hm,hb,hl⟩

#print axioms endpoint
#print axioms extend
#print axioms explicit_bound
#print axioms finite_progression
end ShortFactor
