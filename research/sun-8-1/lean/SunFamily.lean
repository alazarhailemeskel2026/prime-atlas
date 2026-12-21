import Sun128

/-!
# Infinitely many traces with the same discriminant obstruction

Multiplying by 17 + 12√2 preserves m² - 2n² and the two required residue
conditions. The resulting traces are distinct. The discriminant stays -128.
-/

namespace Sun128
set_option autoImplicit false

noncomputable def pell : ℕ → ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (6,4)
    (fun _ z => (17*z.1 + 24*z.2, 12*z.1 + 17*z.2))

theorem step (i : ℕ) : pell (i+1) =
    (17*(pell i).1 + 24*(pell i).2, 12*(pell i).1 + 17*(pell i).2) := rfl

theorem pell_invariants (i : ℕ) :
    (pell i).1^2 - 2*(pell i).2^2 = 4 ∧
    (pell i).1 % 16 = 6 ∧ (pell i).2 % 8 = 4 ∧
    6 + (i : ℤ) ≤ (pell i).1 ∧ 4 ≤ (pell i).2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨h0, hm, hn, lb, hn4⟩ := ih
    rw [step]
    dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩
    · linarith
    all_goals omega

theorem traces_strict : StrictMono (fun i => (pell i).1) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hi := pell_invariants i
  change (pell i).1 < 17*(pell i).1 + 24*(pell i).2
  omega

theorem no_square_eight_mod_sixteen (x : ℤ) : x^2 % 16 ≠ 8 := by
  let i : Fin 16 := ⟨(x%16).toNat,by omega⟩
  have hi : (i.val:ℤ) = x % 16 := by dsimp [i]; omega
  have check : ∀ j : Fin 16, (j.val:ℤ)^2 % 16 ≠ 8 := by decide
  have eq : x^2 % 16 = (x % 16)^2 % 16 := by
    rw [pow_two, pow_two, ← Int.mul_emod]
  rw [eq, ← hi]
  exact check i

theorem family_conditions (i : ℕ) :
    assumptions (pell i).1 (pell i).2 2 ∧ tableRow (pell i).2 2 := by
  obtain ⟨h0, hm, hn, lb, _⟩ := pell_invariants i
  refine ⟨⟨h0,?_,?_⟩,⟨by decide,by omega,by omega⟩⟩
  · rintro ⟨x,hx⟩
    have := sq_nonneg x
    omega
  · rintro ⟨x,hx⟩
    apply no_square_eight_mod_sixteen x
    omega

theorem family_obstruction (δ : ℤ → ℤ → ℤ)
    (hδ : ∀ n d, tableRow n d → δ n d = 4) (i K : ℕ) :
    assumptions (pell i).1 (pell i).2 2 ∧
    -4 * (δ (pell i).2 2)^2 * 2 = -128 ∧
    8*K ≠ classNumber (-4 * (δ (pell i).2 2)^2 * 2) := by
  obtain ⟨h1,h2⟩ := family_conditions i
  rw [hδ _ _ h2]
  exact ⟨h1,by decide,(obstruction K).2.2.2⟩

/-- No upper bound on the traces of counterexamples, even for fixed d=2. -/
theorem arbitrarily_large (δ : ℤ → ℤ → ℤ)
    (hδ : ∀ n d, tableRow n d → δ n d = 4) (bound : ℤ) :
    ∃ m n : ℤ, bound < m ∧ 0 < n ∧ assumptions m n 2 ∧
      -4 * (δ n 2)^2 * 2 = -128 ∧
      ∀ K : ℕ, 8*K ≠ classNumber (-4 * (δ n 2)^2 * 2) := by
  let i := bound.toNat
  obtain ⟨_,_,_,lb,hn⟩ := pell_invariants i
  have h := family_obstruction δ hδ i 0
  exact ⟨(pell i).1,(pell i).2,by dsimp [i] at *; omega,by omega,
    h.1,h.2.1,fun K => (family_obstruction δ hδ i K).2.2⟩

#print axioms traces_strict
#print axioms family_obstruction
#print axioms arbitrarily_large

end Sun128
