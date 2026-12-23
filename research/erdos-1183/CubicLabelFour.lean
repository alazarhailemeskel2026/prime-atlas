import CubicLabelWords

/-!
# Four sites with varying start and step

Four prescribed pairs leave at most `2^20 (L+1)^52` distinct length-L
word pairs with divisor, for any positive affine mesh and squarefree
modulus. All four positions may be internal and the labels may repeat.
Interpolation uses four cubic observations and only the first two affine
ones. A finite family is counted via any representatives for the distinct
outputs, so equal records need only be counted once.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel
open Finset MatrixLabel

def fourKey (Q P i j k l n d : ℕ) :=
  (threeKey Q P i j k n d, carry Q d n l, affineCarry Q P d n j,
    high Q (scaleThree i j k l) (D Q d), high P (j - i) (T Q P d))

def fourBox (L : ℕ) :=
  threeBox L ×ˢ (range (radius L) ×ˢ (range (radius L) ×ˢ (range (L ^ 7) ×ˢ range L)))

def fourBins (L : ℕ) : ℕ := radius L ^ 6 * (radius L * (radius L * (L ^ 7 * L)))

def loss4 (L : ℕ) : ℕ := fourBins L * wordLoss L

variable {α : Type*} {Q P i j k l L n m d e : ℕ}

lemma fourBox_card (L : ℕ) : (fourBox L).card = fourBins L := by
  simp only [fourBox, fourBins, card_product, threeBox_card, card_range]

lemma scaleThree_bound (hj : j < L) (hk : k < L) (hl : l < L) (i : ℕ) :
    scaleThree i j k l ≤ L ^ 7 := by
  calc
    _ ≤ L ^ 3 * L ^ 3 * L := Nat.mul_le_mul
      (Nat.mul_le_mul (scaleTwo_bound hj hk i) (scaleTwo_bound hj hl i))
      ((Nat.sub_le l k).trans hl.le)
    _ = _ := by ring

lemma fourKey_mem (hQ : 0 < Q) (hp : 0 < P)
    (h : i < j) (h' : j < k) (h'' : k < l) (hL : l < L)
    (n d : ℕ) : fourKey Q P i j k l n d ∈ fourBox L := by
  have hk := h''.trans hL
  have hj := h'.trans hk
  simp only [fourBox, fourKey, mem_product, mem_range]
  exact ⟨threeKey_mem hQ h h' hk P n d, carry_small hQ hL d n,
    affineCarry_small hQ hj P d n,
    (high_lt (scaleThree_pos h h' h'') (Nat.mod_lt _ hQ)).trans_le
      (scaleThree_bound hj hk hL i),
    (high_lt (Nat.sub_pos_of_lt h) (T_lt hQ hp d)).trans_le ((Nat.sub_le _ _).trans hj.le)⟩

lemma fourKey_recovers (hQ : 0 < Q) (hp : 0 < P) (h : i < j) (h' : j < k) (h'' : k < l)
    (hs : ∀ z ∈ ({i,j,k,l} : Finset ℕ), pair Q P (n + z * d) = pair Q P (m + z * e))
    (he : fourKey Q P i j k l n d = fourKey Q P i j k l m e) :
    coeffs Q P n d = coeffs Q P m e := by
  simp only [fourKey, threeKey, Prod.mk.injEq] at he
  obtain ⟨⟨⟨e₁,e₂,e₃⟩,f₁,hb,hc⟩,e₄,f₂,hd,ht⟩ := he
  simp only [pair, Prod.mk.injEq] at hs
  have hi := hs i (by simp)
  have hj := hs j (by simp)
  have hk := hs k (by simp)
  have hl := hs l (by simp)
  have hA := four_values h h' h'' (Nat.mod_lt _ hQ) (Nat.mod_lt _ hQ)
    (same_row hQ hi.1 e₁) (same_row hQ hj.1 e₂) (same_row hQ hk.1 e₃)
    (same_row hQ hl.1 e₄) hb hc hd
  have hT := two_affine_values h (T_lt hQ hp n) (T_lt hQ hp m)
    (same_affine hQ hi.2 f₁) (same_affine hQ hj.2 f₂) ht
  simp only [coeffs, Prod.mk.injEq]
  exact ⟨hA.1, hA.2, hT⟩

theorem four_sites (hq : Squarefree Q) (hp : 0 < P) (h : i < j) (h' : j < k)
    (h'' : k < l) (hL : l < L) (S : Finset α) (start step : α → ℕ)
    (hs : ∀ u ∈ S, ∀ v ∈ S, ∀ z ∈ ({i,j,k,l} : Finset ℕ),
      pair Q P (start u + z * step u) = pair Q P (start v + z * step v))
    (hinj : ∀ u ∈ S, ∀ v ∈ S, level Q (step u) = level Q (step v) →
      (∀ z < L, pair Q P (start u + z * step u) = pair Q P (start v + z * step v)) → u = v) :
    S.card ≤ loss4 L := by
  have hQ := Nat.pos_of_ne_zero hq.ne_zero
  have hkey : Cost (fun u => u ∈ S)
      (fun u => fourKey Q P i j k l (start u) (step u)) (fourBins L) :=
    ⟨fourBox L, (fourBox_card L).le, fun u _ => fourKey_mem hQ hp h h' h'' hL _ _⟩
  refine word_count (b := fourBins L) hq hp S start step ?_ hinj
  exact hkey.determines fun u hu v hv he => fourKey_recovers hQ hp h h' h'' (hs u hu v hv) he

lemma floor_argument (L : ℕ) :
    2 * (L * (2 * radius L + 1)) + 1 ≤ 7 * (L + 1) ^ 4 := by
  have hu : 1 ≤ radius L := pow_pos (Nat.succ_pos L) _
  have hv : 1 ≤ (L + 1) ^ 4 := pow_pos (Nat.succ_pos L) _
  have hr : 2 * radius L + 1 ≤ 3 * radius L := by omega
  calc
    _ ≤ 2 * ((L + 1) * (3 * radius L)) + (L + 1) ^ 4 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ L) hr)) hv
    _ = 7 * (L + 1) ^ 4 := by unfold radius; ring

lemma wordLoss_le (L : ℕ) : wordLoss L ≤ 2 ^ 20 * (L + 1) ^ 20 := by
  let x := 2 * (L * (2 * radius L + 1)) + 1
  calc
    wordLoss L = 12 * x ^ 5 := by unfold wordLoss floorLoss; unfold x; ring
    _ ≤ 12 * (7 * (L + 1) ^ 4) ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (floor_argument L) _)
    _ = (12 * 7 ^ 5) * (L + 1) ^ 20 := by
      rw [mul_pow, ← pow_mul, ← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

lemma fourBins_le (L : ℕ) : fourBins L ≤ (L + 1) ^ 32 := by
  have he := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ L) 7) (Nat.le_succ L)
  calc
    _ ≤ radius L ^ 6 * (radius L * (radius L * ((L+1)^7 * (L+1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
    _ = _ := by
      unfold radius
      generalize L + 1 = x
      ring

theorem loss4_le (L : ℕ) : loss4 L ≤ 2 ^ 20 * (L + 1) ^ 52 := by
  apply (Nat.mul_le_mul (fourBins_le L) (wordLoss_le L)).trans
  rw [mul_left_comm, ← pow_add]

#print axioms four_sites
#print axioms loss4_le

end Erdos1183.CubicLabel
