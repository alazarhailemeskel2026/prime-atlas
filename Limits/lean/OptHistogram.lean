import OptTail
set_option autoImplicit false

/-!
# Exact nearest-distance distribution

Distances zero through three use disjoint spheres, because the original
forecasts are at least seven apart. The sixteen complementary words give
the entire distance-six class. The hole count and the size of the cube
then determine the two remaining entries.
-/
namespace Cube.Optimal
open Cube.Simplex

def histogram (f : W 4 → W 14) (d : Nat) := sum 14 (fun x => ind (nearest f x = d))

def optimumHist : Nat → Int
  | 0 => 16
  | 1 => 224
  | 2 => 1456
  | 3 => 5824
  | 4 => 8176
  | 5 => 672
  | 6 => 16
  | _ => 0

private def sphere (r : Nat) := inter (fun d => ind (d=r)) (fun _ => 1) 14 0

private theorem shellSize (r : Nat) (a : W 14) :
    sum 14 (fun y => ind (dist y a = r)) = sphere r := by
  have h := sum_inter (fun d => ind (d=r)) (fun _ => 1) a a
  simp only [Int.mul_one, dist_self] at h
  exact h

private theorem disjointSpheres (f : W 4 → W 14) (eq : Equidistant (parityCode f))
    (r d : Nat) (p : r ≤ 3 ∨ r = 14)
    (hits : ∀ x, nearest f x = d ↔ ∃ i, dist x (f i) = r) :
    histogram f d = 16 * sphere r := by
  have countHits (x : W 14) :
      ind (nearest f x = d) = sum 4 (fun i => ind (dist x (f i) = r)) := by
    by_cases h : nearest f x = d
    · obtain ⟨i,hi⟩ := (hits x).mp h
      have u (j : W 4) : ind (dist x (f j) = r) = ind (j=i) := by
        by_cases e : j=i
        · subst j; simp [ind,hi]
        · have g := (gap f eq j i e).1
          obtain ⟨_,_,v,t⟩ := tripleBounds x (f j) (f i)
          have hn : dist x (f j) ≠ r := by omega
          simp [ind,hn,e]
      rw [sum_congr u, sum_delta]
      simp [ind,h]
    · have u (i : W 4) : ind (dist x (f i) = r) = 0 := by
        have hn : dist x (f i) ≠ r := fun e => h ((hits x).mpr ⟨i,e⟩)
        simp [ind, hn]
      rw [sum_congr u, sum_const, Int.mul_zero]
      simp [ind,h]
  rw [histogram, sum_congr countHits, sum_comm]
  simp only [shellSize, sum_const]
  rfl

private theorem small (f : W 4 → W 14) (eq : Equidistant (parityCode f)) (r : Nat)
    (hr : r ≤ 3) : histogram f r = optimumHist r := by
  have hits (x : W 14) : nearest f x = r ↔ ∃ i, dist x (f i) = r := by
    constructor
    · intro h
      obtain ⟨i,e⟩ := nearest_hit f x
      exact ⟨i,e.symm.trans h⟩
    · rintro ⟨i,h⟩
      have hl := nearest_le f x i
      obtain ⟨j,hj⟩ := nearest_hit f x
      by_cases e : i=j
      · subst j; omega
      have g := (gap f eq i j e).1
      have t := (tripleBounds x (f i) (f j)).2.2.1
      omega
  rw [disjointSpheres f eq r r (Or.inl hr) hits]
  have check : ∀ d : Fin 4, 16 * sphere d.val = optimumHist d.val := by decide +kernel
  exact check ⟨r, Nat.lt_succ_of_le hr⟩

theorem histogram_six (f : W 4 → W 14) (eq : Equidistant (parityCode f)) :
    histogram f 6 = 16 := by
  rw [disjointSpheres f eq 14 6 (Or.inr rfl) (six_iff f eq)]
  decide +kernel

theorem nearest_holes (f : W 4 → W 14) :
    sum 14 (fun x => ind (5 ≤ nearest f x)) = holes14 f := by
  apply sum_congr
  intro x
  by_cases h : 5 ≤ nearest f x
  · have none (i : W 4) : ball (dist x (f i)) = 0 := by
      have d := nearest_le f x i
      unfold ball ind
      split <;> omega
    rw [sum_congr none, sum_const, Int.mul_zero]
    simp [ind, h]
  · obtain ⟨i,e⟩ := nearest_hit f x
    have hit : ball (dist x (f i)) = 1 := by
      unfold ball ind
      split <;> omega
    have lo := term_le_sum (f:= fun j => ball (dist x (f j))) (fun _ => ind_nonneg) i
    have pos : sum 4 (fun j => ball (dist x (f j))) ≠ 0 := by omega
    rw [show ind (5 ≤ nearest f x) = 0 by simp [ind,h]]
    exact (show ind (sum 4 (fun j => ball (dist x (f j))) = 0) = 0 by simp [ind,pos]).symm

private theorem high (f : W 4 → W 14) (eq : Equidistant (parityCode f)) :
    histogram f 5 + histogram f 6 = 688 := by
  have h : holes14 f = 688 := by
    rw [← holes_parity]
    exact exactHoles _ (parityCode_even f) eq
  rw [← nearest_holes] at h
  have entry (x : W 14) :
      ind (5 ≤ nearest f x) = ind (nearest f x = 5) + ind (nearest f x = 6) := by
    have := nearest_le_six f eq x
    unfold ind
    split <;> split <;> split <;> omega
  rw [sum_congr entry, sum_add] at h
  exact h

private theorem allClasses (f : W 4 → W 14) (eq : Equidistant (parityCode f)) :
    histogram f 0 + histogram f 1 + histogram f 2 + histogram f 3 +
    histogram f 4 + histogram f 5 + histogram f 6 = 16384 := by
  have check : ∀ d : Fin 7,
      ind (d.val=0) + ind (d.val=1) + ind (d.val=2) + ind (d.val=3) +
      ind (d.val=4) + ind (d.val=5) + ind (d.val=6) = 1 := by decide +kernel
  have h := sum_congr (fun x => check ⟨nearest f x, Nat.lt_succ_of_le (nearest_le_six f eq x)⟩)
  simp only [sum_add, sum_const] at h
  exact h

/-- Nearest-distance counts for every forecast table whose even extension
is equidistant at distance eight. -/
theorem hist_eq (f : W 4 → W 14) (eq : Equidistant (parityCode f)) (d : Nat) :
    histogram f d = optimumHist d := by
  by_cases h : d ≤ 3
  · exact small f eq d h
  have v := high f eq
  have six := histogram_six f eq
  have tot := allClasses f eq
  rw [small f eq 0 (by decide), small f eq 1 (by decide),
      small f eq 2 (by decide), small f eq 3 (by decide)] at tot
  by_cases d4 : d = 4
  · subst d
    simp only [optimumHist] at tot ⊢
    omega
  by_cases d5 : d = 5
  · subst d
    simp only [optimumHist]
    omega
  by_cases d6 : d = 6
  · subst d
    exact six
  have z (x : W 14) : ind (nearest f x = d) = 0 := by
    have := nearest_le_six f eq x
    unfold ind; split <;> omega
  rw [histogram, sum_congr z, sum_const, Int.mul_zero]
  have de : d = (d-7)+7 := by omega
  rw [de]
  rfl

theorem explicit_histogram (d : Nat) : histogram forecast d = optimumHist d :=
  hist_eq forecast equidistant d

#print axioms nearest_holes
#print axioms hist_eq
#print axioms explicit_histogram
end Cube.Optimal
