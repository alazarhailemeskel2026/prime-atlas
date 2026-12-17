import Dist
set_option autoImplicit false

/-!
A length-independent equality case for the one-step counting bound.
We use only the binary cube, so the statement permits repeated centers.
-/
namespace Cube

variable {n : Nat}

private theorem triangleD (x z a : W n) : dist x a ≤ dist x z + dist z a := by
  induction x with
  | nil => cases z; cases a; exact Nat.le_refl 0
  | cons u x ih =>
    cases z with
    | cons v z =>
      cases a with
      | cons b a =>
        have h := ih z a
        cases u <;> cases v <;> cases b <;> simp [dist] <;> omega

private def Reaches (y a b c : W n) : Prop :=
  ∀ w, dist y w = 1 →
    dist w a < dist y a ∨ dist w b < dist y b ∨ dist w c < dist y c

private def change (x a : Bool) : Nat := if x = a then 0 else 1

private theorem bitLower (x a b c : Bool)
    (h : change (!x) a < change x a ∨ change (!x) b < change x b ∨
         change (!x) c < change x c) :
    1 ≤ change x a + change x b + change x c := by
  omega

private theorem bitExact : ∀ x a b c : Bool, change x a + change x b + change x c = 1 →
    ((a && b) || (b && c) || (a && c)) = x ∧ change a b = change x a + change x b := by
  decide

private theorem countReaches {y a b c : W n} (h : Reaches y a b c) :
    n ≤ dist y a + dist y b + dist y c ∧
    (dist y a + dist y b + dist y c = n →
     maj a b c = y ∧ dist a b = dist y a + dist y b) := by
  induction y with
  | nil => cases a; cases b; cases c; exact ⟨Nat.le_refl 0, fun _ => ⟨rfl, rfl⟩⟩
  | cons x y ih =>
    cases a with
    | cons p a =>
      cases b with
      | cons q b =>
        cases c with
        | cons r c =>
          have lower : 1 ≤ change x p + change x q + change x r := by
            apply bitLower
            have hh := h (.cons (!x) y) (by cases x <;> simp [dist, dist_self])
            simp only [dist, Nat.add_lt_add_iff_right] at hh
            exact hh
          have hTail : Reaches y a b c := by
            intro w hw
            have hw' := h (.cons x w) (by simp [dist, hw])
            simpa only [dist, Nat.add_lt_add_iff_left] using hw'
          obtain ⟨small, exactTail⟩ := ih hTail
          change _ ≤ change x p + dist y a + (change x q + dist y b) + (change x r + dist y c) ∧
            (change x p + dist y a + (change x q + dist y b) + (change x r + dist y c) = _ →
             _ ∧ change p q + dist a b = change x p + dist y a + (change x q + dist y b))
          refine ⟨by omega, fun ht => ?_⟩
          obtain ⟨m₁, d₁⟩ := bitExact x p q r (by omega)
          obtain ⟨m₂, d₂⟩ := exactTail (by omega)
          exact ⟨by simp only [maj, m₁, m₂], by omega⟩

/-- Every covered neighbor steps toward a center in the fifth shell. -/
private theorem neighbor_step {C : Code} (e : EvenCode C) {y : W 15}
    (cv : ∀ w, dist y w = 1 → ∃ i, dist w (C i) ≤ 4)
    (hy : wt y % 2 = 1) (hi : I C y = 0)
    {w : W 15} (hw : dist y w = 1) :
    ∃ i, dist y (C i) = 5 ∧ dist w (C i) < dist y (C i) := by
  obtain ⟨i, h⟩ := cv w hw
  have hzero : inner (dist y (C i)) ≤ 0 := by
    rw [← hi]
    exact term_le_sum (f := fun j => inner (dist y (C j))) (fun _ => ind_nonneg) i
  have p := dist_parity y (C i)
  have even := e i
  have bound := triangleD y w (C i)
  refine ⟨i, ?_⟩
  have h₁ : dist y (C i) ≠ 1 := fun bad => by rw [bad] at hzero; exact (by decide : ¬inner 1 ≤ 0) hzero
  have h₃ : dist y (C i) ≠ 3 := fun bad => by rw [bad] at hzero; exact (by decide : ¬inner 3 ≤ 0) hzero
  constructor <;> omega

/-- Constructive selection from a binary cube. -/
theorem cube_search (p : W n → Prop) (d : ∀ i, p i ∨ ¬p i) :
    (∃ i, p i) ∨ (∀ i, ¬p i) := by
  induction n with
  | zero =>
    rcases d .nil with h | h
    · exact Or.inl ⟨.nil, h⟩
    · exact Or.inr (fun i => by cases i; exact h)
  | succ n ih =>
    rcases ih (fun i => p (.cons false i)) (fun i => d (.cons false i)) with ⟨i, h⟩ | h
    · exact Or.inl ⟨.cons false i, h⟩
    rcases ih (fun i => p (.cons true i)) (fun i => d (.cons true i)) with ⟨i, k⟩ | k
    · exact Or.inl ⟨.cons true i, k⟩
    right
    intro i
    cases i with
    | cons a t => cases a <;> first | exact h t | exact k t

/-- Two five-element coordinate sets never cover the fifteen steps. -/
private theorem outside_pair {C : Code} (e : EvenCode C) {y : W 15}
    (cv : ∀ w, dist y w = 1 → ∃ i, dist w (C i) ≤ 4)
    (hy : wt y % 2 = 1) (hi : I C y = 0)
    (a b : W 15) (ha : dist y a ≤ 5) (hb : dist y b ≤ 5) :
    ∃ i, dist y (C i) = 5 ∧ a ≠ C i ∧ b ≠ C i := by
  rcases cube_search (fun i => dist y (C i) = 5 ∧ a ≠ C i ∧ b ≠ C i)
    (fun _ => Decidable.em _) with found | h
  · exact found
  have h' : Reaches y a b y := by
    intro w hw
    obtain ⟨i, ht, hd⟩ := neighbor_step e cv hy hi hw
    by_cases hac : a = C i
    · exact Or.inl (hac.symm ▸ hd)
    by_cases hbc : b = C i
    · exact Or.inr (Or.inl (hbc.symm ▸ hd))
    exact False.elim (h i ⟨ht, hac, hbc⟩)
  have := (countReaches h').1
  rw [dist_self] at this
  exfalso
  omega

/-- Pick three distinct centers in the fifth shell by taking previously
uncovered steps. -/
private theorem choose_three {C : Code} (e : EvenCode C) {y : W 15}
    (cv : ∀ w, dist y w = 1 → ∃ i, dist w (C i) ≤ 4)
    (hy : wt y % 2 = 1) (hi : I C y = 0) :
    ∃ i j k, dist y (C i) = 5 ∧ dist y (C j) = 5 ∧ dist y (C k) = 5 ∧
            i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have d0 : dist y y ≤ 5 := by rw [dist_self]; decide
  obtain ⟨i, di, _, _⟩ := outside_pair e cv hy hi y y d0 d0
  obtain ⟨j, dj, ab, _⟩ := outside_pair e cv hy hi (C i) y (by omega) d0
  obtain ⟨k, dk, ac, bc⟩ := outside_pair e cv hy hi (C i) (C j) (by omega) (by omega)
  exact ⟨i, j, k, di, dj, dk, fun h => ab (congrArg C h),
      fun h => ac (congrArg C h), fun h => bc (congrArg C h)⟩

/-- Nonnegative finite sums dominate the contributions at two indices. -/
private theorem take_two {f : W n → Int} (h : ∀ x, 0 ≤ f x)
    {u v : W n} (huv : u ≠ v) : f u + f v ≤ sum n f := by
  calc
    f u + f v = sum n (fun x => ind (x=u) * f u + ind (x=v) * f v) := by
      rw [sum_add, sum_mul, sum_mul, sum_delta, sum_delta, Int.one_mul, Int.one_mul]
    _ ≤ sum n f := by
      apply sum_le
      intro x
      by_cases xu : x = u
      · subst x; simp [ind, huv]
      by_cases xv : x = v
      · subst x; simp [ind, xu]
      simp [ind, xu, xv, h]

/-- At three distinct indices, equality means the entire support is there. -/
private theorem take_three {f : W n → Int} (h : ∀ x, 0 ≤ f x)
    {u v z : W n} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    f u + f v + f z ≤ sum n f ∧
    (sum n f = f u + f v + f z → ∀ x, f x ≠ 0 → x = u ∨ x = v ∨ x = z) := by
  let g (x : W n) := ind (x=u) * f u + ind (x=v) * f v + ind (x=z) * f z
  have gs : sum n g = f u + f v + f z := by
    unfold g
    rw [sum_add, sum_add, sum_mul, sum_mul, sum_mul,
      sum_delta, sum_delta, sum_delta, Int.one_mul, Int.one_mul, Int.one_mul]
  have gf : ∀ x, g x ≤ f x := by
    intro x
    by_cases xu : x = u
    · subst x; simp [g, ind, huv, huz]
    by_cases xv : x = v
    · subst x; simp [g, ind, xu, hvz]
    by_cases xz : x = z
    · subst x; simp [g, ind, xu, xv]
    simp [g, ind, xu, xv, xz, h]
  refine ⟨gs ▸ sum_le gf, ?_⟩
  intro heq x hx
  have hz := term_le_sum (f := fun t => f t - g t)
    (fun t => Int.sub_nonneg.mpr (gf t)) x
  rw [sum_sub, gs, heq] at hz
  by_cases xu : x = u
  · exact Or.inl xu
  by_cases xv : x = v
  · exact Or.inr (Or.inl xv)
  by_cases xz : x = z
  · exact Or.inr (Or.inr xz)
  have gx : g x = 0 := by simp [g, ind, xu, xv, xz]
  exact False.elim (hx (by have := h x; omega))

private def ticket (C : Code) (y : W 15) (i j k : W 4) : Int :=
  ind (dist (C i) (C j) = 10) * ind (maj (C i) (C j) (C k) = y)

private theorem ticket_nonneg (C : Code) (y : W 15) (i j k : W 4) :
    0 ≤ ticket C y i j k :=
  Int.mul_nonneg ind_nonneg ind_nonneg

/-- If the three fifth-shell centers are all of them, the one-step sets
partition the coordinates. In particular every ordering gives a ticket. -/
private theorem ticket_ok {C : Code} (e : EvenCode C) {y : W 15}
    (cv : ∀ w, dist y w = 1 → ∃ i, dist w (C i) ≤ 4)
    (hy : wt y % 2 = 1) (hi : I C y = 0) (ht : T C y = 3)
    {i j k : W 4} (di : dist y (C i) = 5) (dj : dist y (C j) = 5)
    (dk : dist y (C k) = 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ticket C y i j k = 1 := by
  have covered : Reaches y (C i) (C j) (C k) := by
    intro w hw
    obtain ⟨r, dr, step⟩ := neighbor_step e cv hy hi hw
    have x := (take_three (f := fun s => band (dist y (C s)))
      (fun _ => ind_nonneg) ij ik jk).2
    unfold T at ht
    rcases x (by rw [ht, di, dj, dk]; decide) r (by rw [dr]; decide) with h | h | h
    · exact Or.inl (h ▸ step)
    · exact Or.inr (Or.inl (h ▸ step))
    · exact Or.inr (Or.inr (h ▸ step))
  obtain ⟨m, d⟩ := (countReaches covered).2 (by rw [di, dj, dk])
  rw [di, dj] at d
  simp [ticket, ind, d, m]

private theorem ticket_pair {C : Code} (e : EvenCode C) {y : W 15}
    (cv : ∀ w, dist y w = 1 → ∃ i, dist w (C i) ≤ 4)
    (hy : wt y % 2 = 1) (hi : I C y = 0) (ht : T C y = 3)
    {i j k : W 4} (di : dist y (C i) = 5) (dj : dist y (C j) = 5)
    (dk : dist y (C k) = 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    2 ≤ sum 4 (fun r => sum 4 (ticket C y i r)) := by
  calc
    2 = ticket C y i j k + ticket C y i k j := by
      rw [ticket_ok e cv hy hi ht di dj dk ij ik jk,
          ticket_ok e cv hy hi ht di dk dj ik ij (Ne.symm jk)]
      decide
    _ ≤ sum 4 (ticket C y i j) + sum 4 (ticket C y i k) :=
      Int.add_le_add (term_le_sum (ticket_nonneg C y i j) k)
        (term_le_sum (ticket_nonneg C y i k) j)
    _ ≤ _ := take_two (fun r => sum_nonneg (ticket_nonneg C y i r)) jk

/-- Local obstruction at an odd word. All ordered triples are counted in
the conclusion. The six permutations of three selected indices suffice. -/
theorem local_exception_step (C : Code) (e : EvenCode C) (y : W 15)
    (hy : wt y % 2 = 1) (hi : I C y = 0)
    (cv : ∀ w, dist y w = 1 → ∃ i, dist w (C i) ≤ 4) :
    3 ≤ T C y ∧ (T C y = 3 →
    6 ≤ sum 4 (fun i => sum 4 (fun j => sum 4 (fun k =>
      ind (dist (C i) (C j) = 10) * ind (maj (C i) (C j) (C k) = y))))) := by
  obtain ⟨i, j, k, di, dj, dk, ij, ik, jk⟩ := choose_three e cv hy hi
  constructor
  · have h := (take_three (f := fun s => band (dist y (C s)))
      (fun _ => ind_nonneg) ij ik jk).1
    rw [di, dj, dk] at h
    exact h
  intro ht
  let f := fun a => sum 4 (fun r => sum 4 (ticket C y a r))
  have fn : ∀ a, 0 ≤ f a := fun a =>
    sum_nonneg (fun r => sum_nonneg (ticket_nonneg C y a r))
  have fi : 2 ≤ f i := ticket_pair e cv hy hi ht di dj dk ij ik jk
  have fj : 2 ≤ f j := ticket_pair e cv hy hi ht dj di dk (Ne.symm ij) jk ik
  have fk : 2 ≤ f k := ticket_pair e cv hy hi ht dk di dj (Ne.symm ik) (Ne.symm jk) ij
  exact Int.le_trans (Int.add_le_add (Int.add_le_add fi fj) fk) (take_three fn ij ik jk).1

/-- A cover of all even words covers all neighbors of every odd word. -/
theorem exception_step (C : Code) (e : EvenCode C) (cv : Covers C) (y : W 15)
    (hy : wt y % 2 = 1) (hi : I C y = 0) :
    3 ≤ T C y ∧ (T C y = 3 →
    6 ≤ sum 4 (fun i => sum 4 (fun j => sum 4 (fun k =>
      ind (dist (C i) (C j) = 10) * ind (maj (C i) (C j) (C k) = y))))) := by
  apply local_exception_step C e y hy hi
  intro w hw
  exact cv w (by have := dist_parity y w; omega)

end Cube
#print axioms Cube.exception_step

