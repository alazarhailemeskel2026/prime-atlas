import WeightedReservoir
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Extending the progression by endpoint choices or a chain of sums

This is the deduction after the common finite-supply estimate in the
bounded-comparability and short-factor proofs. If the carrier contains
a translate of the reserved sums and has fewer than (R+1)² sites, then
the largest normalized weight b is at most R. The sharper left endpoint
(b-1)² makes the interval wide enough to extend even when R=b.

The first extension permits a separate endpoint choice in every
remaining factor. The second permits a nested chain of choices, with
successive normalized jumps of size at most b. This includes the
initial segments of a linear extension. The carrier and base shift
are arbitrary integers throughout.
-/
set_option autoImplicit false
namespace WeightedReservoir
open Finset
noncomputable section

/-- The numerical test forcing the denser range of the finite supply. -/
theorem force_dense {m R b : ℕ} (hc : (R+1) * min b (R+1) ≤ m)
    (ht : m < (R+1)^2) : b ≤ R ∧ (R+1)*b ≤ m ∧ b ≤ m/(R+1) := by
  have h : b ≤ R := by
    by_contra hn
    rw [min_eq_right (show R+1 ≤ b by omega)] at hc
    rw [sq] at ht
    omega
  rw [min_eq_left (show b ≤ R+1 by omega)] at hc
  exact ⟨h,hc,(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])⟩

/-- A spare copy of the maximum beyond b-1 suffices to bridge a jump of size b. -/
theorem bridge {R b : ℕ} (hb : 0 < b) (h : b ≤ R) :
    (b-1)^2 + b ≤ R*b+1 := by
  have he : (b-1)^2 + b = b*b - (b-1) := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [Nat.succ_sub_one]
    exact Nat.eq_sub_of_add_eq (by rw [Nat.succ_eq_add_one]; ring)
  rw [he]
  exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul_right b h).trans (Nat.le_succ _))

/-- Turn a small carrier into a progression in the original integer units. -/
theorem progression (W : Finset ℕ) (R : ℕ) (S : Finset ℤ) (a : ℤ)
    (hW : W.Nonempty) (hpos : ∀ w ∈ W, 0 < w)
    (hS : ∀ n ∈ sums W R, a + (n : ℤ) ∈ S) (ht : S.card < (R+1)^2) :
    let g := W.gcd id
    let b := W.max' hW / g
    0 < g ∧ 0 < b ∧ W.max' hW = g*b ∧ b ≤ R ∧
      (R+1)*b ≤ S.card ∧ b ≤ S.card/(R+1) ∧
      (∀ n : ℕ, (b-1)^2 ≤ n → n ≤ R*b → a + (g : ℤ)*n ∈ S) := by
  let g := W.gcd id
  let b := W.max' hW / g
  have hi : (sums W R).card ≤ S.card := by
    apply card_le_card_of_injOn (fun n : ℕ => a + n) hS
    intro x _ y _ he
    exact Int.ofNat_inj.mp (add_left_cancel he)
  obtain ⟨hg, hb, he, hc, hp⟩ := reservoir W R hW hpos
  obtain ⟨hd, hcount, hd'⟩ := force_dense (hc.trans hi) ht
  refine ⟨hg, hb, he, hd, hcount, hd', ?_⟩
  intro n hl hu
  have hm : g*n ∈ sums W R :=
    hp ((Nat.sub_le _ _).trans hd) (mem_image_of_mem _ (mem_Icc.mpr ⟨hl, hu⟩))
  simpa only [Nat.cast_mul] using hS _ hm

variable {α : Type*}

/-- Adding the two endpoints of each remaining factor extends the
right endpoint by their sum. No disjointness assumption on the
resulting intervals is required. -/
theorem endpoint_cover (I : Finset α) (f : α → ℕ) (l u : ℕ)
    (hf : ∀ i ∈ I, l + f i ≤ u+1) (n : ℕ) (hl : l ≤ n)
    (hu : n ≤ u + ∑ i ∈ I, f i) :
    ∃ K ⊆ I, ∃ y : ℕ, l ≤ y ∧ y ≤ u ∧ n = y + ∑ i ∈ K, f i := by
  classical
  induction I using Finset.induction_on generalizing n with
  | empty =>
    simp only [sum_empty, add_zero] at hu
    exact ⟨∅, Subset.rfl, n, hl, hu, by simp⟩
  | @insert i I hi ih =>
    have hi' := hf i (mem_insert_self i I)
    have hf' : ∀ j ∈ I, l + f j ≤ u + 1 :=
      fun j hj => hf j (mem_insert_of_mem hj)
    rw [sum_insert hi] at hu
    by_cases hx : n ≤ u + ∑ j ∈ I, f j
    · obtain ⟨K, hK, y, hy, hy', he⟩ := ih hf' n hl hx
      exact ⟨K, hK.trans (subset_insert _ _), y, hy, hy', he⟩
    · obtain ⟨K, hK, y, hy, hy', he⟩ :=
        ih hf' (n - f i) (by omega) (by omega)
      refine ⟨insert i K, insert_subset_insert i hK, y, hy, hy', ?_⟩
      rw [sum_insert (fun hm => hi (hK hm))]
      omega

/-- The translates of a sufficiently long interval by a bounded-jump
chain cover the whole interval between their extreme endpoints. -/
theorem chain_cover (f : ℕ → ℕ) (l u k : ℕ) (h0 : f 0 = 0)
    (hf : ∀ i < k, l + f (i+1) ≤ u + f i + 1) (n : ℕ)
    (hl : l ≤ n) (hu : n ≤ u + f k) :
    ∃ i ≤ k, ∃ y : ℕ, l ≤ y ∧ y ≤ u ∧ n = y + f i := by
  induction k with
  | zero =>
    exact ⟨0, le_rfl, n, hl, by omega, by omega⟩
  | succ k ih =>
    by_cases hx : n ≤ u + f k
    · obtain ⟨i, hi, h⟩ := ih (fun j hj => hf j (by omega)) hx
      exact ⟨i, Nat.le_succ_of_le hi, h⟩
    · have hj := hf k (Nat.lt_succ_self k)
      exact ⟨k+1, le_rfl, n - f (k+1), by omega, by omega, by omega⟩

#print axioms force_dense
#print axioms bridge
#print axioms progression
#print axioms endpoint_cover
#print axioms chain_cover
end
end WeightedReservoir

/-!
## Applications of a finite supply of weights

Separate reservations of R objects of each prescribed weight realize
all bounded sums. Their subset sums belong to the available support
whenever the reserved objects are an antichain or are distinct factors
that may each contribute either zero or their selected weight.

The two final results turn the arithmetic estimate into a progression
of actual sites. One uses free endpoint choices in the other factors.
The second uses only the successive prefixes of a chain. No estimate
on the number of discarded objects or any existence assertion for
the reservations is assumed beyond the hypotheses displayed here.
-/
set_option autoImplicit false
namespace WeightedReservoir
open Finset
noncomputable section

variable {α : Type*} {R : ℕ} {W : Finset ℕ}

/-- Any choices of multiplicities can be realized by selecting initial
segments of the reserved copies. -/
theorem realize_copies (e : ℕ × ℕ → α) (w : α → ℕ) (T : Finset α)
    (he : Set.InjOn e (↑(W ×ˢ range R) : Set (ℕ × ℕ)))
    (hT : ∀ p ∈ W ×ˢ range R, e p ∈ T)
    (hw : ∀ p ∈ W ×ˢ range R, w (e p) = p.1) :
    sums W R ⊆ T.powerset.image (fun A => ∑ x ∈ A, w x) := by
  classical
  intro n hn
  obtain ⟨f,hf,rfl⟩ := mem_sums.mp hn
  let D := (W ×ˢ range R).filter (fun p => p.2 < f p.1)
  have hd : D ⊆ W ×ˢ range R := filter_subset _ _
  refine mem_image.mpr ⟨D.image e, mem_powerset.mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hT p (hd hp)
  · have hi : Set.InjOn e (D : Set (ℕ × ℕ)) :=
      fun _ hx _ hy h => he (hd hx) (hd hy) h
    calc
      _ = ∑ p ∈ D, w (e p) := sum_image hi
      _ = ∑ p ∈ D, p.1 := sum_congr rfl (fun p hp => hw p (hd hp))
      _ = ∑ v ∈ W, ∑ i ∈ range R, if i < f v then v else 0 := by
        unfold D
        rw [sum_filter, sum_product]
      _ = _ := by
        apply sum_congr rfl
        intro v hv
        have ha : (range R).filter (fun i => i < f v) = range (f v) := by
          ext i
          simp only [mem_filter,mem_range]
          have := hf v hv
          omega
        rw [← sum_filter, ha, sum_const, card_range]
        simp

/-- When each remaining factor permits zero and a multiple g·f(i),
the progression extends by the sum of the f(i). -/
theorem with_endpoints (W : Finset ℕ) (R : ℕ) (S : Finset ℤ) (a : ℤ)
    (hW : W.Nonempty) (hpos : ∀ w ∈ W, 0 < w)
    (I : Finset α) (f : α → ℕ)
    (hf : ∀ i ∈ I, f i ≤ W.max' hW / W.gcd id)
    (hS : ∀ n ∈ sums W R, ∀ K ⊆ I,
      a + (n : ℤ) + ((W.gcd id : ℕ) : ℤ) * (∑ i ∈ K, f i : ℕ) ∈ S)
    (ht : S.card < (R+1)^2) :
    let g := W.gcd id
    let b := W.max' hW / g
    0 < g ∧ 0 < b ∧ b ≤ R ∧
      ∀ n : ℕ, (b-1)^2 ≤ n → n ≤ R*b + (∑ i ∈ I, f i) →
        a + (g : ℤ) * n ∈ S := by
  let g := W.gcd id
  let b := W.max' hW / g
  have hS₀ : ∀ n ∈ sums W R, a + (n : ℤ) ∈ S :=
    fun n hn => by simpa using hS n hn ∅ (empty_subset I)
  obtain ⟨hg,hb,_,hd,_⟩ := progression W R S a hW hpos hS₀ ht
  obtain ⟨_,_,_,_,hs⟩ := reservoir W R hW hpos
  refine ⟨hg,hb,hd,?_⟩
  intro n hl hu
  have he : ∀ i ∈ I, (b-1)^2 + f i ≤ R*b + 1 :=
    fun i hi => (Nat.add_le_add_left (hf i hi) _).trans (bridge hb hd)
  obtain ⟨K,hK,y,hy,hy',hny⟩ := endpoint_cover I f _ _ he n hl hu
  have hm : g*y ∈ sums W R :=
    hs ((Nat.sub_le _ _).trans hd) (mem_image_of_mem _ (mem_Icc.mpr ⟨hy,hy'⟩))
  rw [hny]
  simpa only [Nat.cast_add, Nat.cast_mul, mul_add, ← add_assoc] using hS _ hm K hK

/-- The same progression is available with a sequence of bounded
jumps in place of the free endpoint choices. -/
theorem with_chain (W : Finset ℕ) (R : ℕ) (S : Finset ℤ) (a : ℤ)
    (hW : W.Nonempty) (hpos : ∀ w ∈ W, 0 < w)
    (k : ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hf : ∀ i < k, f (i+1) ≤ f i + W.max' hW / W.gcd id)
    (hS : ∀ n ∈ sums W R, ∀ i ≤ k,
      a + (n : ℤ) + ((W.gcd id : ℕ) : ℤ) * f i ∈ S)
    (ht : S.card < (R+1)^2) :
    let g := W.gcd id
    let b := W.max' hW / g
    0 < g ∧ 0 < b ∧ b ≤ R ∧
      ∀ n : ℕ, (b-1)^2 ≤ n → n ≤ R*b + f k →
        a + (g : ℤ) * n ∈ S := by
  let g := W.gcd id
  let b := W.max' hW / g
  have hS₀ : ∀ n ∈ sums W R, a + (n : ℤ) ∈ S :=
    fun n hn => by simpa [h0] using hS n hn 0 (Nat.zero_le k)
  obtain ⟨hg,hb,_,hd,_⟩ := progression W R S a hW hpos hS₀ ht
  obtain ⟨_,_,_,_,hs⟩ := reservoir W R hW hpos
  refine ⟨hg,hb,hd,?_⟩
  intro n hl hu
  have he : ∀ i < k, (b-1)^2 + f (i+1) ≤ R*b + f i + 1 := by
    intro i hi
    have hstep : f (i+1) ≤ f i + b := hf i hi
    have hwidth : (b-1)^2 + b ≤ R*b+1 := bridge hb hd
    omega
  obtain ⟨i,hi,y,hy,hy',hny⟩ := chain_cover f _ _ k h0 he n hl hu
  have hm : g*y ∈ sums W R :=
    hs ((Nat.sub_le _ _).trans hd) (mem_image_of_mem _ (mem_Icc.mpr ⟨hy,hy'⟩))
  rw [hny]
  simpa only [Nat.cast_add, Nat.cast_mul, mul_add, ← add_assoc] using hS _ hm i hi

#print axioms realize_copies
#print axioms with_endpoints
#print axioms with_chain
end
end WeightedReservoir
