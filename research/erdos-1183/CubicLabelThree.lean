import CubicLabelInterpolation

/-!
# Three prescribed sites at one stage

The polynomial loss here is explicit. The four observed coordinates are
the cubic labels at three ordered sites and just the first site's affine
label. The step is fixed and positive. The code records the carries at
the sampled sites and two small interpolation quotients, followed by the
digit slots. Its size is independent of the prescribed labels, which may
coincide. All positions are measured from the start of the word.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel
open Finset

def radius (L : ℕ) : ℕ := (L + 1) ^ 3

def threeKey (Q P i j k n d : ℕ) : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ :=
  ((carry Q d n i, carry Q d n j, carry Q d n k), affineCarry Q P d n i,
    high Q (j - i) (B Q d n), high Q (scaleTwo i j k) (C Q d n))

def threeBox (L : ℕ) : Finset ((ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) :=
  let r := range (radius L)
  (r ×ˢ (r ×ˢ r)) ×ˢ (r ×ˢ (r ×ˢ r))

def sample3 (Q P i j k n d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (A Q (n + i * d), A Q (n + j * d), A Q (n + k * d), T Q P (n + i * d))

def loss3 (L : ℕ) : ℕ := 2 * radius L ^ 6

variable {Q P n m d i j k l L : ℕ}

lemma threeBox_card (L : ℕ) : (threeBox L).card = radius L ^ 6 := by
  simp only [threeBox, card_product, card_range]
  ring

lemma radius_bound (h : i < L) : 1 + i + i ^ 2 ≤ radius L := by
  calc
    _ ≤ 1 + L + L ^ 2 := Nat.add_le_add (Nat.add_le_add_left h.le 1)
      (Nat.pow_le_pow_left h.le 2)
    _ ≤ _ := by
      have e : radius L = 1 + L + L ^ 2 + (2 * L + 2 * L ^ 2 + L ^ 3) := by
        unfold radius
        ring
      rw [e]
      exact Nat.le_add_right _ _

lemma carry_small (hQ : 0 < Q) (h : i < L) (d n : ℕ) :
    carry Q d n i < radius L := (carry_lt hQ d n i).trans_le (radius_bound h)

lemma affineCarry_small (hQ : 0 < Q) (h : i < L) (P d n : ℕ) :
    affineCarry Q P d n i < radius L :=
  (affineCarry_lt hQ P d n i).trans_le ((Nat.le_add_right _ _).trans (radius_bound h))

lemma scaleTwo_bound (hj : j < L) (hk : k < L) (i : ℕ) : scaleTwo i j k ≤ L ^ 3 := by
  have h₁ : j - i ≤ L := (Nat.sub_le _ _).trans hj.le
  have h₂ : k - i ≤ L := (Nat.sub_le _ _).trans hk.le
  have h₃ : k - j ≤ L := (Nat.sub_le _ _).trans hk.le
  calc
    _ ≤ L * L * L := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    _ = _ := by ring

lemma diff_bound (h : j < L) (i : ℕ) : j - i ≤ radius L := by
  exact (Nat.sub_le j i).trans ((Nat.le_add_left j 1).trans
    ((Nat.le_add_right _ _).trans (radius_bound h)))

lemma threeKey_mem (hQ : 0 < Q) (h : i < j) (h' : j < k) (hL : k < L)
    (P n d : ℕ) : threeKey Q P i j k n d ∈ threeBox L := by
  have hj := h'.trans hL
  have hi := h.trans hj
  have hs := (scaleTwo_bound hj hL i).trans (Nat.pow_le_pow_left (Nat.le_succ L) 3)
  simp only [threeKey, threeBox, mem_product, mem_range]
  exact ⟨⟨carry_small hQ hi d n, carry_small hQ hj d n, carry_small hQ hL d n⟩,
    affineCarry_small hQ hi P d n,
    (high_lt (Nat.sub_pos_of_lt h) (Nat.mod_lt _ hQ)).trans_le (diff_bound hj i),
    (high_lt (scaleTwo_pos h h') (Nat.mod_lt _ hQ)).trans_le hs⟩

lemma threeKey_recovers (hQ : 0 < Q) (hp : 0 < P) (h : i < j) (h' : j < k)
    (hs : sample3 Q P i j k n d = sample3 Q P i j k m d)
    (he : threeKey Q P i j k n d = threeKey Q P i j k m d) :
    A Q n = A Q m ∧ T Q P n = T Q P m ∧ B Q d n = B Q d m ∧ C Q d n = C Q d m := by
  simp only [sample3, Prod.mk.injEq] at hs
  simp only [threeKey, Prod.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
  obtain ⟨⟨e₁,e₂,e₃⟩,e₄,hb,hc⟩ := he
  have hA := three_values h h' (Nat.mod_lt _ hQ) (Nat.mod_lt _ hQ)
    (same_row hQ h₁ e₁) (same_row hQ h₂ e₂) (same_row hQ h₃ e₃) hb hc
  have hT := Nat.ModEq.add_right_cancel' _ (same_affine hQ h₄ e₄)
  exact ⟨hA.1, hT.eq_of_lt_of_lt (T_lt hQ hp _) (T_lt hQ hp _), hA.2⟩

/-- The residue estimate for an arbitrary finite family in the full period,
with denominators cleared. -/
theorem three_frequency (hq : Squarefree Q) (h6 : Q.Coprime 6) (hd : 0 < d)
    (hp : 0 < P) (h : i < j) (h' : j < k) (hL : k < L)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n < Q ^ 3)
    (hs : ∀ n ∈ S, ∀ m ∈ S, sample3 Q P i j k n d = sample3 Q P i j k m d) :
    S.card * massCost Q P (level Q d) ≤ loss3 L * Q ^ 3 := by
  have hQ := Nat.pos_of_ne_zero hq.ne_zero
  let b := range (common Q d / P + 1) ×ˢ range (common Q d)
  have hb : b.card = (common Q d / P + 1) * common Q d := by simp [b]
  have bound : S.card ≤ (threeBox L ×ˢ b).card := by
    apply card_le_card_of_injOn
      (fun n => (threeKey Q P i j k n d, slots Q P (level Q d) n))
    · intro n _
      exact mk_mem_product (threeKey_mem hQ h h' hL P n d)
        (slots_mem hQ (common_mul_level Q d) P n)
    · intro n hn m hm e
      obtain ⟨hA, hT, hB, hC⟩ := threeKey_recovers hQ hp h h' (hs n hn m hm) (congrArg Prod.fst e)
      exact (recover hq h6 hd hp hA hT hB hC (congrArg Prod.snd e)).eq_of_lt_of_lt
        (hS n hn) (hS m hm)
  rw [card_product, threeBox_card, hb] at bound
  apply (Nat.mul_le_mul_right _ bound).trans
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (multiplicity_cost hQ d P)).trans (by unfold loss3; exact le_of_eq (by ring))

#print axioms threeKey_recovers
#print axioms three_frequency

end Erdos1183.CubicLabel
