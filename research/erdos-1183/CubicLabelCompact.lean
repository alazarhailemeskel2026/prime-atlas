import CubicLabelWords
import CubicLabelWeights

/-!
# Two ways to record the nonconstant bins through an anchor

When the step residue is known, the quadratic bin modulo the common
factor g is also known. Thus one can give the linear bin, the high
part of the quadratic bin and the step residue for a total of Q a²
possibilities. Alternatively one can give both bins in full, one
observed cube residue and the affine slope bin. The second estimate here
uses the actual number of cube residues, independently of its later
prime-factor bound.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel
open Finset MatrixLabel

def slopes (Q P n d : ℕ) : ℕ × ℕ × ℕ × ℕ := (B Q d n, C Q d n, D Q d, T Q P d)

def compactSlope (Q g n d : ℕ) : ℕ × ℕ × ℕ := (B Q d n, C Q d n / g, (d % Q) / g)

def compactBox (Q a : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  range Q ×ˢ (range a ×ˢ range a)

variable {Q P a d e g n m : ℕ} {α : Type*}

lemma C_remainder (hQ : 0 < Q) (hg : g ∣ Q) (hd : g ∣ d) (n : ℕ) :
    C Q d n ≡ (d % Q) ^ 2 / Q [MOD g] := by
  have hu : g ∣ d % Q := ((Nat.mod_modEq d Q).dvd_iff hg).mpr hd
  have h := (C_read hQ d n).of_dvd hg
  rw [show d ^ 2 * Q / Q ^ 2 = d ^ 2 / Q by
    rw [sq Q, Nat.mul_div_mul_right _ _ hQ]] at h
  have hz : g ∣ 3 * d ^ 2 * n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _) _
  have h' := h.trans (hz.modEq_zero_nat.add_left _)
  rw [add_zero] at h'
  apply h'.trans
  have expand : d ^ 2 = (d % Q) ^ 2 + Q * (2 * (d % Q) * (d / Q) + Q * (d / Q) ^ 2) := by
    calc
      _ = (d % Q + Q * (d / Q)) ^ 2 := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [expand, Nat.add_mul_div_left _ _ hQ]
  have hmul : g ∣ 2 * (d % Q) * (d / Q) + Q * (d / Q) ^ 2 :=
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _) (dvd_mul_of_dvd_left hg _)
  simpa only [add_zero] using hmul.modEq_zero_nat.add_left ((d % Q) ^ 2 / Q)

lemma compactSlope_mem (ha : a ∈ Q.divisors) (d n : ℕ) :
    compactSlope Q (Q / a) n d ∈ compactBox Q a := by
  have hQ := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
  have small (x : ℕ) (hx : x < Q) : x / (Q / a) < a := by
    rwa [Nat.div_lt_iff_lt_mul (cofactor_pos ha), he]
  exact mk_mem_product (mem_range.mpr (Nat.mod_lt _ hQ))
    (mk_mem_product (mem_range.mpr (small _ (Nat.mod_lt _ hQ)))
      (mem_range.mpr (small _ (Nat.mod_lt _ hQ))))

lemma compactSlope_recovers (hQ : 0 < Q) (hg : g ∣ Q) (hd : g ∣ d) (he : g ∣ e)
    (hc : compactSlope Q g n d = compactSlope Q g m e) (P : ℕ) :
    slopes Q P n d = slopes Q P m e := by
  simp only [compactSlope, Prod.mk.injEq] at hc
  have hu : d % Q ≡ e % Q [MOD g] :=
    (((Nat.mod_modEq d Q).of_dvd hg).trans hd.modEq_zero_nat).trans
      (he.zero_modEq_nat.trans ((Nat.mod_modEq e Q).of_dvd hg).symm)
  have hde : d % Q = e % Q := joinEq hu hc.2.2
  have hC := C_remainder hQ hg hd n
  rw [hde] at hC
  have eqC := joinEq (hC.trans (C_remainder hQ hg he m).symm) hc.2.1
  have hD : D Q d = D Q e := Nat.ModEq.pow 3 (show d ≡ e [MOD Q] from hde)
  unfold slopes T
  rw [hc.1, eqC, hD, hde]

lemma compact_cost (ha : a ∈ Q.divisors) (P : ℕ) (S : Finset α) (start step : α → ℕ)
    (hL : ∀ u ∈ S, level Q (step u) = a) :
    Cost (fun u => u ∈ S) (fun u => slopes Q P (start u) (step u)) (Q * a ^ 2) := by
  have hQ := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)
  have hg := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha)
  have hs (u) (hu : u ∈ S) : Q / a ∣ step u := by
    rw [← hL u hu, div_level hQ]
    exact Nat.gcd_dvd_right _ _
  have hcode : Cost (fun u => u ∈ S)
      (fun u => compactSlope Q (Q / a) (start u) (step u)) (Q * a ^ 2) :=
    ⟨compactBox Q a, by simp only [compactBox, card_product, card_range, sq, le_refl],
      fun _ _ => compactSlope_mem ha _ _⟩
  exact hcode.determines fun u hu v hv e => compactSlope_recovers hQ hg (hs u hu) (hs v hv) e P

lemma direct_cost (hQ : 0 < Q) (hp : 0 < P) (S : Finset α) (start step : α → ℕ) :
    Cost (fun u => u ∈ S) (fun u => slopes Q P (start u) (step u))
      (Q ^ 2 * (S.image fun u => D Q (step u)).card * P) := by
  let C₃ := S.image fun u => D Q (step u)
  refine ⟨range Q ×ˢ (range Q ×ˢ (C₃ ×ˢ range P)), ?_, ?_⟩
  · simp only [card_product, card_range, C₃]
    exact le_of_eq (by ring)
  · intro u hu
    exact mk_mem_product (mem_range.mpr (Nat.mod_lt _ hQ))
      (mk_mem_product (mem_range.mpr (Nat.mod_lt _ hQ))
        (mk_mem_product (mem_image_of_mem _ hu) (mem_range.mpr (T_lt hQ hp _))))

lemma constant_from_anchor {i : ℕ} (hQ : 0 < Q) (hp : 0 < P)
    (ha : pair Q P (n + i * d) = pair Q P (m + i * e))
    (hb : slopes Q P n d = slopes Q P m e)
    (hc : (carry Q d n i, affineCarry Q P d n i) = (carry Q e m i, affineCarry Q P e m i)) :
    coeffs Q P n d = coeffs Q P m e := by
  simp only [pair, Prod.mk.injEq] at ha
  simp only [slopes, Prod.mk.injEq] at hb
  obtain ⟨hB,hC,hD,hTd⟩ := hb
  have h₁ := same_row hQ ha.1 (congrArg Prod.fst hc)
  rw [hB, hC, hD] at h₁
  have h₂ := same_affine hQ ha.2 (congrArg Prod.snd hc)
  rw [hTd] at h₂
  have hA : A Q n = A Q m := first_recovers (Nat.mod_lt _ hQ) (Nat.mod_lt _ hQ) h₁
  have hT := (Nat.ModEq.add_right_cancel' _ h₂).eq_of_lt_of_lt (T_lt hQ hp _) (T_lt hQ hp _)
  unfold coeffs
  rw [hA, hT, hB, hC, hD, hTd]

def anchorLoss (L : ℕ) : ℕ := radius L ^ 2 * wordLoss L

lemma anchor_word_count {i L b : ℕ} (hq : Squarefree Q) (hp : 0 < P) (hi : i < L)
    (S : Finset α) (start step : α → ℕ)
    (ha : ∀ u ∈ S, ∀ v ∈ S,
      pair Q P (start u + i * step u) = pair Q P (start v + i * step v))
    (hs : Cost (fun u => u ∈ S) (fun u => slopes Q P (start u) (step u)) b)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, level Q (step u) = level Q (step v) →
      (∀ z < L, pair Q P (start u + z * step u) = pair Q P (start v + z * step v)) → u = v) :
    S.card ≤ anchorLoss L * b := by
  have hQ := Nat.pos_of_ne_zero hq.ne_zero
  have hc : Cost (fun u => u ∈ S)
      (fun u => (carry Q (step u) (start u) i, affineCarry Q P (step u) (start u) i))
      (radius L ^ 2) :=
    ⟨range (radius L) ×ˢ range (radius L), by simp [sq],
      fun _ _ => mk_mem_product (mem_range.mpr (carry_small hQ hi _ _))
        (mem_range.mpr (affineCarry_small hQ hi P _ _))⟩
  have hkey := (hs.pair hc).determines (g := fun u => coeffs Q P (start u) (step u))
    (fun u hu v hv he => constant_from_anchor hQ hp (ha u hu v hv)
      (congrArg Prod.fst he) (congrArg Prod.snd he))
  apply (word_count hq hp S start step hkey hinj).trans
  unfold anchorLoss
  exact le_of_eq (by ring)

#print axioms compact_cost
#print axioms direct_cost
#print axioms anchor_word_count

end Erdos1183.CubicLabel
