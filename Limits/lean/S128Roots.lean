import S17Gram
set_option autoImplicit false

namespace Cube.S17.Adv

/- Number the seventeen centers. Orient edges of the graph on the
   eighth shell towards earlier vertices. A root has no earlier
   neighbor, so the roots form an independent set. -/

private def binaryRank : {n : Nat} → W n → Nat
  | _, .nil => 0
  | _, .cons b x => b.toNat + 2 * binaryRank x

private theorem binaryRank_inj {n : Nat} (x y : W n)
    (h : binaryRank x = binaryRank y) : x = y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    cases x with
    | cons b x =>
      cases y with
      | cons c y =>
        cases b <;> cases c <;> simp [binaryRank, Bool.toNat] at h
        all_goals first | omega | exact congrArg (W.cons _) (ih x y (by omega))

def ord8 : Ix → Nat
  | none => 0
  | some x => binaryRank x + 1

theorem ord8_inj {x y : Ix} (h : ord8 x = ord8 y) : x = y := by
  cases x <;> cases y <;> simp only [ord8] at h
  · rfl
  · omega
  · omega
  · exact congrArg some (binaryRank_inj _ _ (by omega))

attribute [local instance] Cube.decExistsWord

def decExistsIx8 (p : Ix → Prop) [DecidablePred p] :
    Decidable (∃ x, p x) :=
  if h : p none then .isTrue ⟨none,h⟩
  else if u : ∃ y, p (some y) then .isTrue (u.elim fun y v => ⟨some y,v⟩)
  else .isFalse (fun ⟨x,v⟩ => by
    cases x with
    | none => exact h v
    | some y => exact u ⟨y,v⟩)

attribute [local instance] decExistsIx8

def root8 (C : Code) (i j : Ix) : Prop :=
  dist (C i) (C j) = 8 ∧
  ¬ ∃ k, ord8 k < ord8 j ∧ dist (C i) (C k) = 8 ∧ dist (C j) (C k) ≤ 8

instance (C : Code) (i j : Ix) : Decidable (root8 C i j) := by
  unfold root8
  infer_instance

private theorem apart (C : Code) (he : EvenCode C) (i j k : Ix)
    (hj : root8 C i j) (hk : root8 C i k) (hne : k ≠ j) :
    10 ≤ dist (C j) (C k) := by
  have u : ¬ dist (C j) (C k) ≤ 8 := by
    intro d
    have r : ord8 k ≠ ord8 j := fun e => hne (ord8_inj e)
    by_cases h : ord8 k < ord8 j
    · exact hj.2 ⟨k,h,hk.1,d⟩
    · rw [dist_symm] at d
      exact hk.2 ⟨j,by omega,hj.1,d⟩
  have p : dist (C j) (C k) % 2 = 0 := by
    rw [dist_parity]
    have := he j
    have := he k
    omega
  omega

private def coeff (C : Code) (i j : Ix) : Int :=
  ind (j=i) + 2 * ind (root8 C i j)

private theorem noSelf (C : Code) (i : Ix) : ¬ root8 C i i := by
  intro h
  have u := h.1
  rw [dist_self] at u
  omega

private theorem rowCenter (C : Code) (i k : Ix) :
    coeff C i i * (15 - 2 * (dist (C i) (C k) : Int)) * coeff C i k =
    15 * ind (k=i) - 2 * ind (root8 C i k) := by
  by_cases h : k=i
  · subst k
    simp [coeff,ind,noSelf,dist_self]
  · by_cases r : root8 C i k
    · simp [coeff,ind,noSelf,h,r,r.1]
    · simp [coeff,ind,noSelf,h,r]

private theorem rowRoot (C : Code) (he : EvenCode C) (i j k : Ix)
    (hj : root8 C i j) (hne : j ≠ i) :
    coeff C i j * (15 - 2 * (dist (C j) (C k) : Int)) * coeff C i k ≤
    80 * ind (k=j) - 20 * ind (root8 C i k) - 2 * ind (k=i) := by
  by_cases h : k=i
  · subst k
    rw [dist_symm, hj.1]
    simp [coeff,ind,hne,Ne.symm hne,noSelf,hj]
  by_cases e : k=j
  · subst k
    simp [coeff,ind,hne,hj,dist_self]
  by_cases r : root8 C i k
  · have lo := apart C he i j k hj r e
    simp [coeff,ind,hne,hj,h,e,r]
    omega
  · simp [coeff,ind,hne,hj,h,e,r]

/-- There are at most three roots. In the quadratic form of the sign
    vectors, give weight one to the center and two to each root. With
    r ≥ 4 roots the center contributes 15 - 2r ≤ 7. Each root contributes
    at most 80 - 20r - 2 ≤ -2, contradicting positive semidefiniteness. -/
theorem roots_le_three (C : Code) (he : EvenCode C) (i : Ix) :
    s17 (fun j => ind (root8 C i j)) ≤ 3 := by
  apply Decidable.byContradiction
  intro h
  have row (j : Ix) :
      s17 (fun k => coeff C i j * (15 - 2 * (dist (C j) (C k) : Int)) * coeff C i k)
      ≤ 7 * ind (j=i) - 2 * ind (root8 C i j) := by
    by_cases e : j=i
    · subst j
      rw [s17_congr (rowCenter C i), s17_sub, mul_s17, mul_s17, s17_delta]
      simp [ind,noSelf] at h ⊢
      omega
    by_cases r : root8 C i j
    · have u := s17_le (fun k => rowRoot C he i j k r e)
      rw [s17_sub, s17_sub, mul_s17, mul_s17, mul_s17, s17_delta, s17_delta] at u
      refine Int.le_trans u ?_
      rw [show ind (j=i) = 0 from if_neg e, show ind (root8 C i j) = 1 from if_pos r]
      omega
    · simp [coeff,ind,e,r,s17_const]
  have u := Int.le_trans (signsPSD C (coeff C i)) (s17_le row)
  rw [s17_sub, mul_s17, mul_s17, s17_delta] at u
  omega

end Cube.S17.Adv
#print axioms Cube.S17.Adv.roots_le_three
