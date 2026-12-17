import S128Roots
import S128Overlap
set_option autoImplicit false

namespace Cube.S17.Adv
attribute [local instance] decExistsIx8

/- Charge the hit by j whenever some earlier center also hits t.
   At least one hit escapes this charge at each covered target.
   It is enough to find *one* earlier neighbor for each nonroot.
   No extraction of a spanning forest or choice function is needed. -/

private def repeatHit (C : Code) (j : Ix) (t : W 15) : Int :=
  ind (dist t (C j) ≤ 4 ∧ ∃ k, ord8 k < ord8 j ∧ dist t (C k) ≤ 4)

private theorem firstHit (C : Code) (t : W 15) (j : Ix) (h : dist t (C j) ≤ 4) :
    ∃ k, dist t (C k) ≤ 4 ∧ ¬ ∃ x, ord8 x < ord8 k ∧ dist t (C x) ≤ 4 := by
  suffices ∀ (n : Nat) (a : Ix), ord8 a = n → dist t (C a) ≤ 4 →
      ∃ k, dist t (C k) ≤ 4 ∧ ¬ ∃ x, ord8 x < ord8 k ∧ dist t (C x) ≤ 4 from
    this _ j rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a e ha
    by_cases h' : ∃ x, ord8 x < ord8 a ∧ dist t (C x) ≤ 4
    · obtain ⟨x,hx,d⟩ := h'
      exact ih (ord8 x) (by omega) x rfl d
    · exact ⟨a,ha,h'⟩

private theorem repeatsWithFirst (C : Code) (t : W 15) (he : wt t % 2 = 0) :
    s17 (fun j => repeatHit C j t) + 1 ≤ mass C t + hole C t := by
  by_cases h : ∃ j, dist t (C j) ≤ 4
  · obtain ⟨j,hj⟩ := h
    obtain ⟨k,hk,hmin⟩ := firstHit C t j hj
    have u (x : Ix) : repeatHit C x t + ind (x = k) ≤ ball (dist t (C x)) := by
      by_cases e : x=k
      · subst x
        simp [repeatHit,ind,ball,hk,hmin]
      by_cases v : dist t (C x) ≤ 4
      · simp only [show ind (x=k) = 0 from if_neg e, Int.add_zero,ball,
          show ind (dist t (C x) ≤ 4) = 1 from if_pos v]
        exact ind_le_one
      · simp [repeatHit,ind,ball,e,v]
    have r := s17_le u
    rw [s17_add, s17_delta] at r
    exact Int.le_trans r (Int.le_add_of_nonneg_right ind_nonneg)
  · have hm (j : Ix) : ball (dist t (C j)) = 0 := if_neg (fun e => h ⟨j,e⟩)
    have hr (j : Ix) : repeatHit C j t = 0 := if_neg (fun e => h ⟨j,e.1⟩)
    have z : mass C t = 0 := by rw [mass, s17_congr hm, s17_const, Int.mul_zero]
    rw [s17_congr hr, s17_const, hole, z]
    simp [ind,he]

private theorem commonLeRepeat (C : Code) (i j k : Ix) (e : ord8 k < ord8 j)
    (t : W 15) :
    ind (dist t (C i) = 8) * cap (dist t (C j)) * cap (dist t (C k)) ≤
    ind (dist t (C i) = 8) * repeatHit C j t := by
  have nn : 0 ≤ ind (dist t (C i) = 8) * repeatHit C j t :=
    Int.mul_nonneg ind_nonneg ind_nonneg
  by_cases a : dist t (C j) % 2 = 0 ∧ dist t (C j) ≤ 4
  · by_cases b : dist t (C k) % 2 = 0 ∧ dist t (C k) ≤ 4
    · have r : repeatHit C j t = 1 := if_pos ⟨a.2,k,e,b.2⟩
      rw [show cap (dist t (C j)) = 1 from if_pos a,
        show cap (dist t (C k)) = 1 from if_pos b,r,Int.mul_one]
      exact Int.le_refl _
    · rw [show cap (dist t (C k)) = 0 from if_neg b,Int.mul_zero]
      exact nn
  · rw [show cap (dist t (C j)) = 0 from if_neg a,Int.mul_zero,Int.zero_mul]
    exact nn

private theorem repeatsPerRow (C : Code) (he : EvenCode C) (hd : Distinct C) (i j : Ix) :
    36 * (ind (edge C i j = 8) - ind (root8 C i j)) ≤
    sum 15 (fun t => ind (dist t (C i) = 8) * repeatHit C j t) := by
  have nn : 0 ≤ sum 15 (fun t => ind (dist t (C i) = 8) * repeatHit C j t) :=
    sum_nonneg (fun _ => Int.mul_nonneg ind_nonneg ind_nonneg)
  by_cases v : edge C i j = 8
  · have d : dist (C i) (C j) = 8 := by unfold edge kind at v; omega
    by_cases r : root8 C i j
    · rw [show ind (edge C i j = 8) = 1 from if_pos v, show ind (root8 C i j) = 1 from if_pos r]
      exact nn
    obtain ⟨k,e,d',u⟩ : ∃ k, ord8 k < ord8 j ∧ dist (C i) (C k) = 8 ∧
        dist (C j) (C k) ≤ 8 := Decidable.byContradiction (fun h => r ⟨d,h⟩)
    have p : dist (C j) (C k) % 2 = 0 := by
      rw [dist_parity]
      have := he j
      have := he k
      omega
    have ne : C j ≠ C k := by
      intro h
      have := congrArg ord8 (hd j k h)
      omega
    rw [show ind (edge C i j = 8) = 1 from if_pos v, show ind (root8 C i j) = 0 from if_neg r]
    exact Int.le_trans (common8 _ _ _ d d' p u ne) (sum_le (commonLeRepeat C i j k e))
  · rw [show ind (edge C i j = 8) = 0 from if_neg v]
    have : 0 ≤ ind (root8 C i j) := ind_nonneg
    omega

private theorem repeatTotal (C : Code) (he : EvenCode C) (hd : Distinct C) (i : Ix) :
    36 * (count C i 8 - 3) ≤
    sum 15 (fun t => ind (dist t (C i) = 8) * s17 (fun j => repeatHit C j t)) := by
  have a := s17_le (repeatsPerRow C he hd i)
  rw [mul_s17,s17_sub,s17_sum_comm] at a
  simp only [mul_s17] at a
  have b := roots_le_three C he i
  unfold count
  omega

private def cost8 (d : Nat) : Int :=
  330 * ind (kind d = 4) + 540 * ind (kind d = 6) + 645 * ind (kind d = 8) +
    645 * ind (kind d = 10)

private theorem bound8 : ∀ j : Fin 16, j.val % 2 = 0 →
    inter (fun d => ind (d = 8)) ball 15 j.val ≤ cost8 j.val := by
  decide +kernel

private theorem size8 :
    inter (fun d => ind (d = 8)) (fun _ => 1) 15 0 = 6435 := by decide +kernel

private theorem capacity8 (C : Code) (he : EvenCode C) (i : Ix) :
    sum 15 (fun t => ind (dist t (C i) = 8) * mass C t) ≤
    330 * count C i 4 + 540 * count C i 6 + 645 * count C i 8 + 645 * count C i 10 := by
  calc
    _ = s17 (fun j => inter (fun d => ind (d = 8)) ball 15 (dist (C i) (C j))) := by
      simp only [mass, ← mul_s17]
      rw [sum_s17_comm]
      exact s17_congr (fun j => sum_inter (fun d => ind (d = 8)) ball (C i) (C j))
    _ ≤ s17 (fun j => cost8 (dist (C i) (C j))) := by
      apply s17_le
      intro j
      have p : dist (C i) (C j) % 2 = 0 := by
        rw [dist_parity]
        have := he i
        have := he j
        omega
      exact bound8 ⟨_,Nat.lt_succ_of_le (dist_le _ _)⟩ p
    _ = _ := by simp only [cost8,s17_add,mul_s17,count,edge]

/-- Capacity on the eighth shell must allow for every covered target
    and at least 36 additional hits for each nonroot. -/
theorem shell8 (C : Code) (he : EvenCode C) (hd : Distinct C) (hh : holes C ≤ 127) (i : Ix) :
    6308 + 36 * (count C i 8 - 3) ≤
    330 * count C i 4 + 540 * count C i 6 + 645 * count C i 8 + 645 * count C i 10 := by
  have lower (t : W 15) :
      ind (dist t (C i) = 8) * s17 (fun j => repeatHit C j t) + ind (dist t (C i) = 8) ≤
      ind (dist t (C i) = 8) * mass C t + hole C t := by
    by_cases hit : dist t (C i) = 8
    · have p : wt t % 2 = 0 := by
        have a := dist_parity t (C i)
        have := he i
        omega
      simp only [show ind (dist t (C i) = 8) = 1 from if_pos hit,Int.one_mul]
      exact repeatsWithFirst C t p
    · simp only [show ind (dist t (C i) = 8) = 0 from if_neg hit,Int.zero_mul,Int.zero_add]
      exact ind_nonneg
  have r := sum_le lower
  rw [sum_add,sum_add] at r
  have s := sum_inter (fun d => ind (d = 8)) (fun _ => 1) (C i) (C i)
  simp only [Int.mul_one, dist_self,size8] at s
  have a := repeatTotal C he hd i
  have b := capacity8 C he i
  unfold holes at hh
  omega

end Cube.S17.Adv
#print axioms Cube.S17.Adv.shell8
