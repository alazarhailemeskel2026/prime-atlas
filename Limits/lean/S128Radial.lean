import S128Guard
import S128Extra
set_option autoImplicit false
namespace Cube.S17.Adv

private theorem radial_test (C : Code) (he : EvenCode C) (i : Ix)
    (p : Nat → Prop) [DecidablePred p] (pe : ∀ d, p d → d % 2 = 0)
    (cost : Nat → Int) (bound : ∀ j : Fin 16, j.val % 2 = 0 →
      inter (fun d => ind (p d)) ball 15 j.val ≤ cost j.val) :
    inter (fun d => ind (p d)) (fun _ => 1) 15 0 ≤
      s17 (fun j => cost (dist (C i) (C j))) + holes C := by
  calc
    _ = sum 15 (fun y => ind (p (dist y (C i)))) := by
      have h := sum_inter (fun d => ind (p d)) (fun _ => 1) (C i) (C i)
      simp only [Int.mul_one, dist_self] at h
      exact h.symm
    _ ≤ sum 15 (fun y => ind (p (dist y (C i))) * mass C y + hole C y) := by
      apply sum_le
      intro y
      by_cases h : p (dist y (C i))
      · have par := pe _ h
        rw [dist_parity] at par
        have hi := he i
        have hy : wt y % 2 = 0 := by omega
        have mn : 0 ≤ mass C y := s17_nonneg (fun _ => ind_nonneg)
        simp only [hole, ind, h, hy, ↓reduceIte, Int.one_mul, true_and]
        split <;> omega
      · simp only [ind, h, ↓reduceIte, Int.zero_mul, Int.zero_add]
        exact ind_nonneg
    _ = s17 (fun j =>
          inter (fun d => ind (p d)) ball 15 (dist (C i) (C j))) + holes C := by
      rw [sum_add]
      apply congrArg (· + holes C)
      simp only [mass, ← mul_s17]
      rw [sum_s17_comm]
      exact s17_congr (fun j => sum_inter (fun d => ind (p d)) ball (C i) (C j))
    _ ≤ _ := by
      apply Int.add_le_add _ (Int.le_refl _)
      apply s17_le
      intro j
      have par : dist (C i) (C j) % 2 = 0 := by
        rw [dist_parity]
        have hi := he i
        have hj := he j
        omega
      exact bound ⟨_, Nat.lt_succ_of_le (dist_le _ _)⟩ par

private def cost6 (d : Nat) : Int :=
  715 * ind (kind d = 2) + 715 * ind (kind d = 4) + 595 * ind (kind d = 6) +
    420 * ind (kind d = 8) + 210 * ind (kind d = 10)

private def cost8 (d : Nat) : Int :=
  330 * ind (kind d = 4) + 540 * ind (kind d = 6) + 645 * ind (kind d = 8) +
    645 * ind (kind d = 10) - 150 * ind (d = 12) - 645 * ind (d = 14)

private def cost10 (d : Nat) : Int :=
  126 * ind (kind d = 6) + 301 * ind (kind d = 8) + 1001 * ind (kind d = 10) -
    275 * ind (d = 12)

private def cost12 (d : Nat) : Int :=
  35 * ind (kind d = 8) + 455 * ind (kind d = 10)

private def cost810 (d : Nat) : Int :=
  330 * ind (kind d = 4) + 666 * ind (kind d = 6) + 946 * ind (kind d = 8) +
    1146 * ind (kind d = 10) + 75 * ind (d = 12)

private theorem bound6 : ∀ j : Fin 16, j.val % 2 = 0 →
    inter (fun d => ind (d = 6)) ball 15 j.val ≤ cost6 j.val := by
  decide +kernel

private theorem size6 :
    inter (fun d => ind (d = 6)) (fun _ => 1) 15 0 = 5005 := by decide +kernel


private theorem bound8 : ∀ j : Fin 16, j.val % 2 = 0 →
    inter (fun d => ind (d = 8)) ball 15 j.val ≤ cost8 j.val := by
  decide +kernel

private theorem size8 :
    inter (fun d => ind (d = 8)) (fun _ => 1) 15 0 = 6435 := by decide +kernel


private theorem bound10 : ∀ j : Fin 16, j.val % 2 = 0 →
    inter (fun d => ind (d = 10)) ball 15 j.val ≤ cost10 j.val := by
  decide +kernel

private theorem size10 :
    inter (fun d => ind (d = 10)) (fun _ => 1) 15 0 = 3003 := by decide +kernel


private theorem bound12 : ∀ j : Fin 16, j.val % 2 = 0 →
    inter (fun d => ind (d = 12)) ball 15 j.val ≤ cost12 j.val := by
  decide +kernel

private theorem size12 :
    inter (fun d => ind (d = 12)) (fun _ => 1) 15 0 = 455 := by decide +kernel


private theorem bound810 : ∀ j : Fin 16, j.val % 2 = 0 →
    inter (fun d => ind (d = 8 ∨ d = 10)) ball 15 j.val ≤ cost810 j.val := by
  decide +kernel

private theorem size810 :
    inter (fun d => ind (d = 8 ∨ d = 10)) (fun _ => 1) 15 0 = 9438 := by decide +kernel

/-- The counts of distances twelve and fourteen give the two
    contributions to the excess hidden by truncation. -/
private theorem select (a b c d e t u : Int) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hnum : t + u ≤ e)
    (h6 : 4878 ≤ 715 * a + 715 * b + 595 * c + 420 * d + 210 * e)
    (h8 : 6308 ≤ 330 * b + 540 * c + 645 * d + 645 * e - 150 * t - 645 * u)
    (h10 : 2876 ≤ 126 * c + 301 * d + 1001 * e - 275 * t)
    (h12 : 328 ≤ 35 * d + 455 * e)
    (h810 : 9311 ≤ 330 * b + 666 * c + 946 * d + 1146 * e + 75 * t)
    (forest : 6308 + 36 * (d-3) ≤ 330*b + 540*c + 645*d + 645*e) :
    admitted a b c d e ∧ t + 2 * u ≤ boundExtra b c d e := by
  unfold admitted
  have h8' : t ≤ (330 * b + 540 * c + 645 * d + 645 * e - 6308) / 150 :=
    (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 150)).2 (by omega)
  have h10' : t ≤ (126 * c + 301 * d + 1001 * e - 2876) / 275 :=
    (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 275)).2 (by omega)
  refine ⟨⟨h6,h12,by omega, by omega, by omega, by omega, forest⟩, ?_⟩
  unfold boundExtra slack8
  have ht₁ : t + 2 * u ≤ (330 * b + 540 * c + 645 * d + 645 * e - 6308) / 150 :=
    (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 150)).2 (by omega)
  have ht₂ : t + 2 * u ≤ (330 * b + 540 * c + 645 * d + 645 * e - 6308 + 345 * e) / 495 :=
    (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 495)).2 (by omega)
  omega

theorem radial (C : Code) (he : EvenCode C) (_hd : Distinct C)
    (hh : holes C ≤ 127) (i : Ix)
    (forest : 6308 + 36 * (count C i 8 - 3) ≤ 330 * count C i 4 + 540 * count C i 6 +
      645 * count C i 8 + 645 * count C i 10) :
    admitted (count C i 2) (count C i 4) (count C i 6)
      (count C i 8) (count C i 10) ∧
    extra C i ≤ boundExtra (count C i 4) (count C i 6) (count C i 8) (count C i 10) := by
  have ht : 0 ≤ s17 (fun j => ind (dist (C i) (C j) = 12)) := s17_nonneg (fun _ => ind_nonneg)
  have hu : 0 ≤ s17 (fun j => ind (dist (C i) (C j) = 14)) := s17_nonneg (fun _ => ind_nonneg)
  have hnum : s17 (fun j => ind (dist (C i) (C j) = 12)) +
      s17 (fun j => ind (dist (C i) (C j) = 14)) ≤ count C i 10 := by
    rw [← s17_add]
    apply s17_le
    intro j
    unfold edge kind ind
    split <;> split <;> split <;> omega
  have h6 := radial_test C he i (fun d => d = 6) (by intro d; omega) cost6 bound6
  simp only [size6,cost6,s17_add,mul_s17] at h6
  have h8 := radial_test C he i (fun d => d = 8) (by intro d; omega) cost8 bound8
  simp only [size8,cost8,s17_add,s17_sub,mul_s17] at h8
  have h10 := radial_test C he i (fun d => d = 10) (by intro d; omega) cost10 bound10
  simp only [size10,cost10,s17_add,s17_sub,mul_s17] at h10
  have h12 := radial_test C he i (fun d => d = 12) (by intro d; omega) cost12 bound12
  simp only [size12,cost12,s17_add,mul_s17] at h12
  have h810 := radial_test C he i (fun d => d = 8 ∨ d = 10) (by intro d; omega) cost810 bound810
  simp only [size810,cost810,s17_add,mul_s17] at h810
  simp only [extra, s17_add, mul_s17]
  unfold count edge at hnum forest ⊢
  exact select _ _ _ _ _ _ _ ht hu hnum (by omega) (by omega) (by omega) (by omega) (by omega) forest

end Cube.S17.Adv
#print axioms Cube.S17.Adv.radial
