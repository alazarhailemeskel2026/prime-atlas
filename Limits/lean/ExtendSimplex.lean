import ExtendHoles
import ExtendRandom
import Inter

set_option autoImplicit false
namespace Cube.Simplex

/-! A punctured binary simplex code gives a concrete shared-randomness
scheme. We count its errors by intersections, without searching the cube.
The calculation works for any sixteen even words of length 15 whose
pairwise distances are eight. -/

def Equidistant (C : Code) : Prop :=
  ∀ i j, i ≠ j → dist (C i) (C j) = 8

private def e (x y : Bool) : Nat := if x = y then 0 else 1
private def med (a b c : Bool) : Bool := (a && b) || (b && c) || (a && c)

private theorem fourBits : ∀ x a b c d : Bool,
    e a b + e a c + e a d + e b c + e b d + e c d ≤
    2 + e x a + e x b + e x c + e x d := by decide +kernel

private theorem four {n : Nat} (x a b c d : W n) :
    dist a b + dist a c + dist a d + dist b c + dist b d + dist c d ≤
    2*n + dist x a + dist x b + dist x c + dist x d := by
  induction x with
  | nil => cases a; cases b; cases c; cases d; decide
  | cons y x ih =>
    cases a with | cons A a =>
    cases b with | cons B b =>
    cases c with | cons C c =>
    cases d with | cons D d =>
    have step := fourBits y A B C D
    have base := ih a b c d
    unfold e at step
    simp only [dist]
    omega

private theorem threeBits : ∀ a b c : Bool,
    2*e (med a b c) a + e b c = e a b + e a c ∧
    2*e (med a b c) b + e a c = e a b + e b c ∧
    2*e (med a b c) c + e a b = e a c + e b c := by decide +kernel

private theorem three {n : Nat} (a b c : W n) :
    2*dist (maj a b c) a + dist b c = dist a b + dist a c ∧
    2*dist (maj a b c) b + dist a c = dist a b + dist b c ∧
    2*dist (maj a b c) c + dist a b = dist a c + dist b c := by
  induction a with
  | nil => cases b; cases c; decide
  | cons A a ih =>
    cases b with | cons B b =>
    cases c with | cons C c =>
    obtain ⟨u,v,w⟩ := ih b c
    have step := threeBits A B C
    unfold e med at step
    obtain ⟨u',v',w'⟩ := step
    simp only [maj,dist]
    exact ⟨by omega, by omega, by omega⟩

private theorem closeBits : ∀ x a b c : Bool,
    e a b + e a c + e b c + 2*e x (med a b c) ≤
    2*(e x a + e x b + e x c) := by decide +kernel

private theorem close {n : Nat} (x a b c : W n) :
    dist a b + dist a c + dist b c + 2*dist x (maj a b c) ≤
    2*(dist x a + dist x b + dist x c) := by
  induction x with
  | nil => cases a; cases b; cases c; decide
  | cons y x ih =>
    cases a with | cons A a =>
    cases b with | cons B b =>
    cases c with | cons C c =>
    have step := closeBits y A B C
    have base := ih a b c
    unfold e med at step
    simp only [maj,dist]
    omega

private def cap (d : Nat) : Int := ind (d % 2 = 0 ∧ d ≤ 4)

private theorem capCount (a : W 15) : sum 15 (fun y => cap (dist y a)) = 1471 := by
  have h := sum_inter cap (fun _ => 1) a a
  simp only [Int.mul_one,dist_self] at h
  rw [h]
  decide +kernel

private theorem capTwo (a b : W 15) (h : dist a b = 8) :
    sum 15 (fun y => cap (dist y a) * cap (dist y b)) = 70 := by
  rw [sum_inter,h]
  decide +kernel

private theorem capThree (a b c : W 15)
    (ab : dist a b = 8) (ac : dist a c = 8) (bc : dist b c = 8) :
    sum 15 (fun y => cap (dist y a) * cap (dist y b) * cap (dist y c)) = 1 := by
  rw [← sum_delta (maj a b c)]
  refine sum_congr (fun y => ?_)
  by_cases h : y = maj a b c
  · obtain ⟨A,B,C⟩ := three a b c
    have u : dist y a = 4 := by rw [h]; omega
    have v : dist y b = 4 := by rw [h]; omega
    have w : dist y c = 4 := by rw [h]; omega
    rw [u,v,w,ind,if_pos h]
    decide +kernel
  · have t := close y a b c
    have s : dist y (maj a b c) ≠ 0 := fun z => h ((dist_zero _ _).mp z)
    rw [ind,if_neg h]
    unfold cap ind
    split <;> split <;> split <;> first | decide | omega

private def M (C : Code) (y : W 15) : Int := sum 4 (fun i => cap (dist y (C i)))

private theorem larger {n : Nat} (f g : W n → Int)
    (h : sum n g < sum n f) : ∃ i, g i < f i := by
  let x := SharedCoins.best n (fun j => f j - g j)
  refine ⟨x, ?_⟩
  apply Decidable.byContradiction
  intro hn
  have bad : sum n f ≤ sum n g := by
    refine sum_le (fun j => ?_)
    have v : f j - g j ≤ f x - g x := SharedCoins.best_max (fun u => f u - g u) j
    omega
  omega

private theorem hit {d : Nat} {k : Int} (h : k < cap d) (pos : 0 ≤ k) :
    d ≤ 4 ∧ k = 0 := by
  unfold cap ind at h
  split at h <;> constructor <;> omega

private theorem off {i j : W 4} (h : ind (i = j) = 0) : j ≠ i := by
  intro eq
  simp [eq,ind] at h

private theorem multiplicity (C : Code) (eq : Equidistant C) (y : W 15) :
    M C y ≤ 3 := by
  apply Decidable.byContradiction
  intro hn
  let f := fun i => cap (dist y (C i))
  have h : 3 < sum 4 f := Int.lt_of_not_ge hn
  obtain ⟨i,hi⟩ := larger f (fun _ => 0) (by rw [sum_const]; omega)
  have ai := (hit hi (Int.le_refl _)).1
  obtain ⟨j,hj⟩ := larger f (fun u => ind (u=i)) (by rw [sum_delta]; omega)
  obtain ⟨aj,ij⟩ := hit hj ind_nonneg
  obtain ⟨k,hk⟩ := larger f (fun u => ind (u=i) + ind (u=j))
    (by rw [sum_add,sum_delta,sum_delta]; omega)
  have ki : 0 ≤ ind (k=i) := ind_nonneg
  have kj : 0 ≤ ind (k=j) := ind_nonneg
  obtain ⟨ak,hk'⟩ := hit hk (by omega)
  obtain ⟨l,hl⟩ := larger f (fun u => ind (u=i) + ind (u=j) + ind (u=k))
    (by rw [sum_add,sum_add,sum_delta,sum_delta,sum_delta]; omega)
  have li : 0 ≤ ind (l=i) := ind_nonneg
  have lj : 0 ≤ ind (l=j) := ind_nonneg
  have lk : 0 ≤ ind (l=k) := ind_nonneg
  obtain ⟨al,hl'⟩ := hit hl (by omega)
  have q := four y (C i) (C j) (C k) (C l)
  rw [eq i j (off ij),eq i k (off (by omega)),eq i l (off (by omega)),
    eq j k (off (by omega)),eq j l (off (by omega)),eq k l (off (by omega))] at q
  omega

private theorem capSq (d : Nat) : cap d * cap d = cap d := by
  unfold cap ind
  split <;> decide

private theorem capSandwich (d u : Nat) : cap d * cap u * cap d = cap d * cap u := by
  rw [Int.mul_right_comm,capSq]

private theorem two (C : Code) (eq : Equidistant C) (i j : W 4) :
    sum 15 (fun y => cap (dist y (C i)) * cap (dist y (C j))) =
    70 + 1401 * ind (j=i) := by
  by_cases h : j=i
  · subst j
    simp only [capSq,capCount,ind,if_true]
    decide
  · rw [capTwo _ _ (eq i j (Ne.symm h)),ind,if_neg h]
    decide

private theorem triples (C : Code) (eq : Equidistant C) (i j k : W 4) :
    sum 15 (fun y => cap (dist y (C i)) * cap (dist y (C j)) * cap (dist y (C k))) =
    1 + 69 * ind (j=i) + (69 + 1263 * ind (j=i)) * ind (k=j) + 69 * ind (k=i) := by
  by_cases ji : j=i
  · subst j
    simp only [capSq,two C eq]
    by_cases ki : k=i <;> simp [ind,ki]
  · by_cases ki : k=i
    · subst k
      simp only [capSandwich,two C eq]
      simp [ind,ji,Ne.symm ji]
    · by_cases kj : k=j
      · subst k
        simp only [Int.mul_assoc,capSq,two C eq]
        simp [ind,ji]
      · rw [capThree _ _ _ (eq _ _ (Ne.symm ji)) (eq _ _ (Ne.symm ki)) (eq _ _ (Ne.symm kj))]
        simp [ind,ji,ki,kj]

private theorem firstMoment (C : Code) : sum 15 (M C) = 23536 := by
  unfold M
  rw [sum_comm]
  simp only [capCount,sum_const]
  decide

private theorem secondMoment (C : Code) (eq : Equidistant C) :
    sum 15 (fun y => M C y * M C y) = 40336 := by
  have expand (f : W 4 → Int) :
      sum 4 f * sum 4 f = sum 4 (fun i => sum 4 (fun j => f i * f j)) := by
    simp only [mul_sum,sum_mul]
  have swap (i : W 4) :
      sum 15 (fun y => sum 4 (fun j => cap (dist y (C i)) * cap (dist y (C j)))) =
      2521 := by
    rw [sum_comm]
    simp only [two C eq, sum_add, mul_sum, sum_delta, sum_const]
    decide
  simp only [M,expand]
  rw [sum_comm]
  simp only [swap,sum_const]
  decide

private theorem thirdMoment (C : Code) (eq : Equidistant C) :
    sum 15 (fun y => M C y * M C y * M C y) = 77296 := by
  have expand (f : W 4 → Int) :
      sum 4 f * sum 4 f * sum 4 f =
      sum 4 (fun i => sum 4 (fun j => sum 4 (fun k => f i * f j * f k))) := by
    simp only [mul_sum,sum_mul]
  have swap (i j : W 4) :
      sum 15 (fun y => sum 4 (fun k =>
        cap (dist y (C i)) * cap (dist y (C j)) * cap (dist y (C k)))) =
      154 + 2367 * ind (j=i) := by
    rw [sum_comm]
    simp only [triples C eq, sum_add, mul_sum, sum_delta, sum_const]
    by_cases h : j=i <;> simp [ind,h]
  have swap' (i : W 4) :
      sum 15 (fun y => sum 4 (fun j => sum 4 (fun k =>
        cap (dist y (C i)) * cap (dist y (C j)) * cap (dist y (C k))))) = 4831 := by
    rw [sum_comm]
    simp only [swap]
    simp only [sum_add, mul_sum, sum_delta, sum_const]
    decide
  simp only [M,expand]
  rw [sum_comm]
  simp only [swap',sum_const]
  decide

private theorem withoutOdd (C : Code) (ev : EvenCode C) (y : W 15) :
    ind (M C y = 0) = hole C y + ind (wt y % 2 = 1) := by
  by_cases h : wt y % 2 = 0
  · have same : M C y = mass C y := by
      refine sum_congr (fun i => ?_)
      have p : dist y (C i) % 2 = 0 := by
        rw [dist_parity]
        have := ev i
        omega
      simp [cap,ball,p]
    simp [hole,ind,h,same]
  · have h' : wt y % 2 = 1 := by omega
    have zero : M C y = 0 := by
      have each : ∀ i, cap (dist y (C i)) = 0 := by
        intro i
        have p : dist y (C i) % 2 = 1 := by
          rw [dist_parity]
          have := ev i
          omega
        simp [cap,ind,p]
      rw [M,sum_congr each,sum_const,Int.mul_zero]
    simp [hole,ind,h',zero]

private theorem sieve (C : Code) (eq : Equidistant C) (y : W 15) :
    6 * ind (M C y = 0) =
    6 - 11 * M C y + 6 * (M C y * M C y) - M C y * M C y * M C y := by
  have lo : 0 ≤ M C y := sum_nonneg (fun _ => ind_nonneg)
  have hi := multiplicity C eq y
  have opt : M C y = 0 ∨ M C y = 1 ∨ M C y = 2 ∨ M C y = 3 := by omega
  rcases opt with v|v|v|v <;> rw [v] <;> decide

theorem exactHoles (C : Code) (ev : EvenCode C) (eq : Equidistant C) : holes C = 688 := by
  have h := sum_congr (sieve C eq)
  rw [mul_sum,sum_congr (withoutOdd C ev),sum_add,odd_sum,sum_sub,sum_add,sum_sub,
    sum_const,mul_sum,firstMoment,mul_sum,secondMoment C eq,thirdMoment C eq] at h
  unfold holes
  omega

/- The fourteen coordinates are the nonempty XOR combinations of the
   four bits, except the XOR of all four. The parity bit restores it. -/

private def row (a b c d : Bool) : W 14 :=
  .cons a (.cons b (.cons (a ^^ b)
  (.cons c (.cons (a ^^ c) (.cons (b ^^ c) (.cons (a ^^ b ^^ c)
  (.cons d (.cons (a ^^ d) (.cons (b ^^ d) (.cons (a ^^ b ^^ d)
  (.cons (c ^^ d) (.cons (a ^^ c ^^ d) (.cons (b ^^ c ^^ d) .nil)))))))))))))

private def word (a b c d : Bool) : W 4 := .cons a (.cons b (.cons c (.cons d .nil)))

def forecast : W 4 → W 14
  | .cons a (.cons b (.cons c (.cons d .nil))) => row a b c d

private theorem table : ∀ a b c d u v w t : Bool,
    word a b c d ≠ word u v w t →
    dist (appendParity (row a b c d)) (appendParity (row u v w t)) = 8 := by
  decide +kernel

private theorem bits (i : W 4) : ∃ a b c d, i = word a b c d := by
  cases i with | cons a i =>
  cases i with | cons b i =>
  cases i with | cons c i =>
  cases i with | cons d i =>
  cases i
  exact ⟨a,b,c,d,rfl⟩

theorem equidistant : Equidistant (parityCode forecast) := by
  intro i j h
  obtain ⟨a,b,c,d,rfl⟩ := bits i
  obtain ⟨u,v,w,t,rfl⟩ := bits j
  exact table a b c d u v w t h

theorem puncturedHoles : holes14 forecast = 688 := by
  rw [← holes_parity]
  exact exactHoles _ (parityCode_even _) equidistant

open SharedCoins in
theorem translated (x : W 14) :
    sum 14 (fun s => failure (translatedWriter forecast s) (translatedReader forecast s) x)
      = 688 := by
  rw [exactTranslation,puncturedHoles]

#print axioms exactHoles
#print axioms puncturedHoles
#print axioms translated
end Cube.Simplex
