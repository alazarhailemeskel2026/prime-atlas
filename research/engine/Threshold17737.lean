import Init

/-!
The least prime over positive natural coordinates with a*b = 17737.
There are no sign, symbol or parity assumptions. The divisor checks are
evaluated by the kernel. Only Init is imported.
-/

namespace AtlasThreshold17737

def IsPrime (n : Nat) : Prop :=
  1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

variable {q p a b x y T : Nat}

/-- If n < r², a nontrivial factorization must have a factor below r. -/
private theorem by_trial (n r : Nat) (hn : 1 < n) (hr : n < r*r)
    (table : (List.range r).all (fun d => decide (d < 2) || n % d != 0) = true) :
    IsPrime n := by
  have small (d : Nat) (hd : d ∣ n) : d = 1 ∨ r ≤ d := by
    have hpos := Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt hn)
    by_cases h : d < r
    · have ht := List.all_eq_true.mp table d (List.mem_range.mpr h)
      simp [Nat.mod_eq_zero_of_dvd hd] at ht
      omega
    · omega
  refine ⟨hn,?_⟩
  intro d hd
  rcases small d hd with h | h
  · exact Or.inl h
  obtain ⟨c,hc⟩ := hd
  rcases small c ⟨d,hc.trans (Nat.mul_comm d c)⟩ with h' | h'
  · exact Or.inr (by simpa [h'] using hc.symm)
  · have := Nat.mul_le_mul h h'
    omega

theorem prime_17737 : IsPrime 17737 :=
  by_trial 17737 148 (by decide) (by decide) (by decide +kernel)

theorem prime_21787 : IsPrime 21787 :=
  by_trial 21787 148 (by decide) (by decide) (by decide +kernel)

/-- A represented value at most twice q can arise only from the reduced form. -/
theorem reduced (hq : IsPrime q) (hab : a*b = q) (hx : 0 < x) (hy : 0 < y)
    (hf : p = a*x^2 + 2*b*y^2) (hs : p ≤ 2*q) :
    a = q ∧ b = 1 ∧ x = 1 ∧ p = q + 2*y^2 := by
  rcases hq.2 a ⟨b,hab.symm⟩ with ha | ha
  · have hb : b = q := by simpa [ha] using hab
    have h1 : 1 ≤ x^2 := Nat.pow_le_pow_left hx 2
    have h2 : 1 ≤ y^2 := Nat.pow_le_pow_left hy 2
    have h3 := Nat.mul_le_mul_left (2*q) h2
    simp only [ha,hb,Nat.one_mul] at hf
    omega
  · rw [ha] at hab
    have hb := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hq.1)
      (hab.trans (Nat.mul_one q).symm)
    have he : x = 1 := by
      by_cases h : x = 1
      · exact h
      have h4 : 4 ≤ x^2 := Nat.pow_le_pow_left (by omega : 2 ≤ x) 2
      have hqpos := hq.1
      have := Nat.mul_le_mul_left a h4
      omega
    exact ⟨ha,hb,he,by simpa [ha,hb,he] using hf⟩

/-- A cover supplies a proper nontrivial divisor for every positive index below T. -/
def Covered (q T : Nat) : Prop :=
  ∀ z : Nat, 0 < z → z < T →
    ∃ d : Nat, 1 < d ∧ d < q+2*z^2 ∧ d ∣ q+2*z^2

theorem covered_bound (hq : IsPrime q) (hp : IsPrime p) (hab : a*b = q)
    (hx : 0 < x) (hy : 0 < y) (hf : p = a*x^2 + 2*b*y^2)
    (hcover : Covered q T) :
    min (q+2*T^2) (2*q+1) ≤ p := by
  by_cases hs : p ≤ 2*q
  · obtain ⟨_,_,_,he⟩ := reduced hq hab hx hy hf hs
    have hT : T ≤ y := by
      by_cases h : y < T
      · obtain ⟨d,hl,hu,hd⟩ := hcover y hy h
        rw [← he] at hu hd
        have := hp.2 d hd
        omega
      · omega
    have := Nat.pow_le_pow_left hT 2
    exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  · exact Nat.le_trans (Nat.min_le_right _ _) (by omega)

def divisors : List Nat := [3,5,7,11,13,29,43]

/-- List.range 44, shifted by one, contains all 44 indices, even and odd. -/
theorem all_44 (z : Nat) (hz : 0 < z) (hlt : z < 45) :
    ∃ d ∈ divisors, 1 < d ∧ d < 17737+2*z^2 ∧ d ∣ 17737+2*z^2 := by
  have table : (List.range 44).all (fun j =>
      divisors.any (fun d => decide
        (1 < d ∧ d < 17737+2*(j+1)^2 ∧ d ∣ 17737+2*(j+1)^2))) = true := by
    decide +kernel
  have hv := List.all_eq_true.mp table (z-1) (List.mem_range.mpr (by omega))
  rw [show z-1+1 = z by omega] at hv
  obtain ⟨d,hm,h⟩ := List.any_eq_true.mp hv
  exact ⟨d,hm,of_decide_eq_true h⟩

theorem covered_45 : Covered 17737 45 := by
  intro z hz hlt
  obtain ⟨d,_,h⟩ := all_44 z hz hlt
  exact ⟨d,h⟩

theorem prime_floor (hab : a*b = 17737) (hx : 0 < x) (hy : 0 < y)
    (hf : p = a*x^2 + 2*b*y^2) (hp : IsPrime p) :
    21787 ≤ p := by
  exact covered_bound prime_17737 hp hab hx hy hf covered_45

theorem attained :
    IsPrime 17737 ∧ IsPrime 21787 ∧ 17737*1 = 17737 ∧
    0 < (1:Nat) ∧ 0 < (45:Nat) ∧ 21787 = 17737*1^2 + 2*1*45^2 :=
  ⟨prime_17737,prime_21787,by decide⟩

theorem equality_iff (hab : a*b = 17737) (hx : 0 < x) (hy : 0 < y)
    (hf : p = a*x^2 + 2*b*y^2) :
    p = 21787 ↔ a = 17737 ∧ b = 1 ∧ x = 1 ∧ y = 45 := by
  constructor
  · intro h
    obtain ⟨ha,hb,hx1,he⟩ := reduced prime_17737 hab hx hy hf (by omega)
    refine ⟨ha,hb,hx1,?_⟩
    by_cases hsmall : y < 45
    · have hl : y^2 ≤ 44^2 := Nat.pow_le_pow_left (by omega : y ≤ 44) 2
      omega
    by_cases hlarge : 45 < y
    · have hu : 46^2 ≤ y^2 := Nat.pow_le_pow_left (by omega : 46 ≤ y) 2
      omega
    omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact hf

#check covered_bound
#check all_44
#check prime_floor
#check attained
#check equality_iff
#print axioms prime_17737
#print axioms prime_21787
#print axioms reduced
#print axioms covered_bound
#print axioms all_44
#print axioms covered_45
#print axioms prime_floor
#print axioms attained
#print axioms equality_iff
end AtlasThreshold17737
