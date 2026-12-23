import CubicLabelCarries

/-!
# Interpolation for integer bins on arbitrary sites

Divide differences symbolically before passing to modular relations.
At each elimination we retain a positive scale (a product of index
differences). A residue below the modulus is recovered from its scaled
congruence by recording a quotient smaller than that scale. In particular
no difference of two positions must be invertible modulo either mesh.
The scales in this file have degrees one, three and seven.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

def scaleTwo (i j k : ℕ) : ℕ := (j - i) * (k - i) * (k - j)

def scaleThree (i j k l : ℕ) : ℕ := scaleTwo i j k * scaleTwo i j l * (l - k)

def high (Q s x : ℕ) : ℕ := s * x / Q

variable {Q s u v w x y p q p' q' a b c f a' b' c' f' i j k l : ℕ}

lemma high_lt (hs : 0 < s) (hx : x < Q) : high Q s x < s := by
  unfold high
  exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hx)).mpr
    (Nat.mul_lt_mul_of_pos_left hx hs)

lemma high_recovers (hs : 0 < s) (h : s * x ≡ s * y [MOD Q])
    (he : high Q s x = high Q s y) : x = y :=
  Nat.eq_of_mul_eq_mul_left hs (joinEq h he)

lemma scaleTwo_pos (h : i < j) (h' : j < k) : 0 < scaleTwo i j k :=
  Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt (h.trans h')))
    (Nat.sub_pos_of_lt h')

lemma scaleThree_pos (h : i < j) (h' : j < k) (h'' : k < l) : 0 < scaleThree i j k l :=
  Nat.mul_pos (Nat.mul_pos (scaleTwo_pos h h') (scaleTwo_pos h (h'.trans h'')))
    (Nat.sub_pos_of_lt h'')

lemma diff_scaled (h : u * p ≡ u * p' [MOD Q]) (h' : v * q ≡ v * q' [MOD Q])
    (e : q = p + w * x) (e' : q' = p' + w * y) :
    u * v * w * x ≡ u * v * w * y [MOD Q] := by
  have r := h'.mul_left u
  have t := h.mul_left v
  rw [← mul_assoc, ← mul_assoc v u, mul_comm v u] at t
  rw [← mul_assoc, ← mul_assoc u v, e, e', mul_add, mul_add] at r
  rw [mul_assoc (u * v), mul_assoc (u * v)]
  exact t.add_left_cancel r

def rowOne (b c f i j : ℕ) : ℕ := b + (i + j) * c + (i ^ 2 + i * j + j ^ 2) * f

def rowTwo (c f i j k : ℕ) : ℕ := c + (i + j + k) * f

lemma row_diff (h : i < j) (a b c f : ℕ) :
    row a b c f j = row a b c f i + (j - i) * rowOne b c f i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
  unfold row rowOne
  rw [Nat.add_sub_cancel_left]
  ring

lemma rowOne_diff (h : j < k) (b c f i : ℕ) :
    rowOne b c f i k = rowOne b c f i j + (k - j) * rowTwo c f i j k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
  unfold rowOne rowTwo
  rw [Nat.add_sub_cancel_left]
  ring

lemma rowTwo_diff (h : k < l) (c f i j : ℕ) :
    rowTwo c f i j l = rowTwo c f i j k + (l - k) * f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
  unfold rowTwo
  rw [Nat.add_sub_cancel_left]
  ring

lemma two_rows (h : i < j)
    (hi : row a b c f i ≡ row a' b' c' f' i [MOD Q])
    (hj : row a b c f j ≡ row a' b' c' f' j [MOD Q]) :
    (j - i) * rowOne b c f i j ≡ (j - i) * rowOne b' c' f' i j [MOD Q] := by
  rw [row_diff h, row_diff h] at hj
  exact hi.add_left_cancel hj

lemma three_rows (h : i < j) (h' : j < k)
    (hi : row a b c f i ≡ row a' b' c' f' i [MOD Q])
    (hj : row a b c f j ≡ row a' b' c' f' j [MOD Q])
    (hk : row a b c f k ≡ row a' b' c' f' k [MOD Q]) :
    scaleTwo i j k * rowTwo c f i j k ≡ scaleTwo i j k * rowTwo c' f' i j k [MOD Q] :=
  diff_scaled (two_rows h hi hj) (two_rows (h.trans h') hi hk)
    (rowOne_diff h' _ _ _ _) (rowOne_diff h' _ _ _ _)

lemma four_rows (h : i < j) (h' : j < k) (h'' : k < l)
    (hi : row a b c f i ≡ row a' b' c' f' i [MOD Q])
    (hj : row a b c f j ≡ row a' b' c' f' j [MOD Q])
    (hk : row a b c f k ≡ row a' b' c' f' k [MOD Q])
    (hl : row a b c f l ≡ row a' b' c' f' l [MOD Q]) :
    scaleThree i j k l * f ≡ scaleThree i j k l * f' [MOD Q] :=
  diff_scaled (three_rows h h' hi hj hk) (three_rows h (h'.trans h'') hi hj hl)
    (rowTwo_diff h'' _ _ _ _) (rowTwo_diff h'' _ _ _ _)

lemma first_recovers (ha : a < Q) (ha' : a' < Q)
    (hi : row a b c f i ≡ row a' b c f i [MOD Q]) : a = a' := by
  unfold row at hi
  have e := Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _
    (Nat.ModEq.add_right_cancel' _ hi))
  exact e.eq_of_lt_of_lt ha ha'

theorem three_values (h : i < j) (h' : j < k) (ha : a < Q) (ha' : a' < Q)
    (hi : row a b c f i ≡ row a' b' c' f i [MOD Q])
    (hj : row a b c f j ≡ row a' b' c' f j [MOD Q])
    (hk : row a b c f k ≡ row a' b' c' f k [MOD Q])
    (hb : high Q (j - i) b = high Q (j - i) b')
    (hc : high Q (scaleTwo i j k) c = high Q (scaleTwo i j k) c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h₂ := three_rows h h' hi hj hk
  unfold rowTwo at h₂
  rw [mul_add, mul_add] at h₂
  have ec := high_recovers (scaleTwo_pos h h') (Nat.ModEq.add_right_cancel' _ h₂) hc
  subst c'
  have h₁ := two_rows h hi hj
  unfold rowOne at h₁
  simp only [mul_add] at h₁
  have eb := high_recovers (Nat.sub_pos_of_lt h)
    (Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ h₁)) hb
  subst b'
  exact ⟨first_recovers ha ha' hi, rfl, rfl⟩

theorem four_values (h : i < j) (h' : j < k) (h'' : k < l) (ha : a < Q) (ha' : a' < Q)
    (hi : row a b c f i ≡ row a' b' c' f' i [MOD Q])
    (hj : row a b c f j ≡ row a' b' c' f' j [MOD Q])
    (hk : row a b c f k ≡ row a' b' c' f' k [MOD Q])
    (hl : row a b c f l ≡ row a' b' c' f' l [MOD Q])
    (hb : high Q (j - i) b = high Q (j - i) b')
    (hc : high Q (scaleTwo i j k) c = high Q (scaleTwo i j k) c')
    (hf : high Q (scaleThree i j k l) f = high Q (scaleThree i j k l) f') :
    (a = a' ∧ b = b' ∧ c = c') ∧ f = f' := by
  have ef := high_recovers (scaleThree_pos h h' h'') (four_rows h h' h'' hi hj hk hl) hf
  subst f'
  exact ⟨three_values h h' ha ha' hi hj hk hb hc, rfl⟩

theorem two_affine_values (h : i < j) (ha : a < Q) (ha' : a' < Q)
    (hi : a + i * b ≡ a' + i * b' [MOD Q]) (hj : a + j * b ≡ a' + j * b' [MOD Q])
    (hb : high Q (j - i) b = high Q (j - i) b') : a = a' ∧ b = b' := by
  have e (a b : ℕ) : a + j * b = a + i * b + (j - i) * b := by
    rw [add_assoc, ← add_mul, Nat.add_sub_of_le h.le]
  rw [e, e] at hj
  have eb := high_recovers (Nat.sub_pos_of_lt h) (hi.add_left_cancel hj) hb
  subst b'
  exact ⟨(Nat.ModEq.add_right_cancel' _ hi).eq_of_lt_of_lt ha ha', rfl⟩

#print axioms three_values
#print axioms four_values
#print axioms two_affine_values

end Erdos1183.CubicLabel
