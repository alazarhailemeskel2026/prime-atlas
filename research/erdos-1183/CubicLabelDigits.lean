import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Cubic labels and the multiplicity for fixed coefficient bins

The numerator below is the cubic in the paper with common denominator
`Q^3`. At nonnegative sites the cubic mesh label is read by dividing by
`Q^2` and reducing modulo `Q`. The coefficients of degrees 1 and 2 are
measured in that same mesh. This file proves the triangular recovery of
the three base-`Q` digits for a fixed positive step, and bounds the number
of residues sharing the three bins and the anchor's affine label.
The only modulus hypotheses needed here are squarefreeness and coprimality
to 6. No primality or size condition on the number of affine bins is used.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

open Finset

/-- Numerator of the cubic phase. -/
def num (Q n : ℕ) : ℕ := n ^ 3 * Q ^ 2 + n ^ 2 * Q + n

/-- Numerators of the two intermediate coefficients on a progression. -/
def lin (Q d n : ℕ) : ℕ := 3 * n ^ 2 * d * Q ^ 2 + 2 * n * d * Q + d

def quad (Q d n : ℕ) : ℕ := 3 * n * d ^ 2 * Q ^ 2 + d ^ 2 * Q

def A (Q n : ℕ) : ℕ := num Q n / Q ^ 2 % Q

def T (Q P n : ℕ) : ℕ := P * (n % Q) / Q

def B (Q d n : ℕ) : ℕ := lin Q d n / Q ^ 2 % Q

def C (Q d n : ℕ) : ℕ := quad Q d n / Q ^ 2 % Q

/-- Fixed-step cost for the divisor `a = Q / gcd Q d`. -/
def massCost (Q P a : ℕ) : ℕ := Q * a ^ 2 * min P (Q / a)

variable {Q P d a g n m : ℕ}

/-- The step's common factor and complementary divisor. -/
def common (Q d : ℕ) : ℕ := Q.gcd d

def level (Q d : ℕ) : ℕ := Q / common Q d

lemma common_dvd (Q d : ℕ) : common Q d ∣ Q := Nat.gcd_dvd_left _ _

lemma level_dvd (Q d : ℕ) : level Q d ∣ Q :=
  Nat.div_dvd_of_dvd (common_dvd Q d)

lemma common_mul_level (Q d : ℕ) : common Q d * level Q d = Q :=
  Nat.mul_div_cancel' (common_dvd Q d)

lemma div_level (hQ : 0 < Q) (d : ℕ) : Q / level Q d = common Q d :=
  Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos (level_dvd Q d) hQ)
    (common_mul_level Q d).symm

lemma joinMod {r s : ℕ} (h : n ≡ m [MOD r])
    (k : n / r ≡ m / r [MOD s]) : n ≡ m [MOD r * s] := by
  have e : n % r = m % r := h
  have l := (k.mul_left' r).add_left (n % r)
  rwa [Nat.mod_add_div, e, Nat.mod_add_div] at l

lemma joinEq {r : ℕ} (h : n ≡ m [MOD r]) (k : n / r = m / r) : n = m := by
  have e : n % r = m % r := h
  exact (Nat.mod_add_div n r).symm.trans (by rw [e, k, Nat.mod_add_div])

lemma A_shift (hQ : 0 < Q) (u w : ℕ) :
    A Q (u + Q ^ 2 * w) ≡ A Q u + w [MOD Q] := by
  have e : num Q (u + Q ^ 2 * w) =
      num Q u + Q ^ 2 * (w + Q *
        (3 * u ^ 2 * Q * w + 3 * u * Q ^ 3 * w ^ 2 + Q ^ 5 * w ^ 3 +
          2 * u * w + Q ^ 2 * w ^ 2)) := by unfold num; ring
  unfold A
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hQ 2)]
  simp only [Nat.ModEq, Nat.mod_mod, Nat.add_mul_mod_self_left, ← Nat.add_assoc,
    Nat.mod_add_mod]

lemma B_shift (hQ : 0 < Q) (d u v : ℕ) :
    B Q d (u + Q * v) ≡ B Q d u + 2 * d * v [MOD Q] := by
  have e : lin Q d (u + Q * v) =
      lin Q d u + Q ^ 2 * (2 * d * v + Q * (6 * u * v * d + 3 * Q * v ^ 2 * d)) := by
    unfold lin
    ring
  unfold B
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hQ 2)]
  simp only [Nat.ModEq, Nat.mod_mod, Nat.add_mul_mod_self_left, ← Nat.add_assoc,
    Nat.mod_add_mod]

lemma C_read (hQ : 0 < Q) (d n : ℕ) :
    C Q d n ≡ d ^ 2 * Q / Q ^ 2 + 3 * d ^ 2 * n [MOD Q] := by
  have e : quad Q d n = d ^ 2 * Q + Q ^ 2 * (3 * d ^ 2 * n) := by unfold quad; ring
  unfold C
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hQ 2)]
  exact Nat.mod_modEq _ _

/-- A short additional index for the first digit after reading the affine label. -/
def firstSlot (Q P a n : ℕ) : ℕ := P * (n % Q) % Q / (P * a)

/-- The high part of the second digit after reducing that digit modulo `a`. -/
def secondSlot (Q a n : ℕ) : ℕ := n / Q % Q / a

def slots (Q P a n : ℕ) : ℕ × ℕ := (firstSlot Q P a n, secondSlot Q a n)

lemma slots_mem (hQ : 0 < Q) (he : g * a = Q) (P n : ℕ) :
    slots Q P a n ∈ range (g / P + 1) ×ˢ range g := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ⟨g, by rw [mul_comm, he]⟩ hQ
  refine mk_mem_product (mem_range.mpr (Nat.lt_succ_of_le ?_)) (mem_range.mpr ?_)
  · unfold firstSlot
    calc
      _ ≤ Q / (P * a) := Nat.div_le_div_right (Nat.mod_lt _ hQ).le
      _ = g / P := by rw [← he, Nat.mul_div_mul_right _ _ ha]
  · unfold secondSlot
    rw [Nat.div_lt_iff_lt_mul ha, he]
    exact Nat.mod_lt _ hQ

lemma first_recover (hp : 0 < P) (ha : a ∣ Q) (hc : n ≡ m [MOD a])
    (ht : T Q P n = T Q P m) (hs : firstSlot Q P a n = firstSlot Q P a m) :
    n ≡ m [MOD Q] := by
  have hu : n % Q ≡ m % Q [MOD a] :=
    ((Nat.mod_modEq n Q).of_dvd ha).trans (hc.trans ((Nat.mod_modEq m Q).of_dvd ha).symm)
  have hw : P * (n % Q) % Q ≡ P * (m % Q) % Q [MOD P * a] := by
    apply Nat.ModEq.add_right_cancel' (Q * T Q P n)
    rw [show P * (n % Q) % Q + Q * T Q P n = P * (n % Q) from Nat.mod_add_div _ _,
      ht, show P * (m % Q) % Q + Q * T Q P m = P * (m % Q) from Nat.mod_add_div _ _]
    exact hu.mul_left' P
  have hw' := joinEq hw hs
  exact Nat.eq_of_mul_eq_mul_left hp (joinEq hw' ht)

lemma second_recover (hQ : 0 < Q) (ha : a ∣ Q) (hc : a.Coprime (2 * d))
    (hu : n ≡ m [MOD Q]) (hb : B Q d n = B Q d m)
    (hs : secondSlot Q a n = secondSlot Q a m) :
    n ≡ m [MOD Q ^ 2] := by
  have l := B_shift hQ d (n % Q) (n / Q)
  have r := B_shift hQ d (m % Q) (m / Q)
  rw [Nat.mod_add_div, hb, show n % Q = m % Q from hu] at l
  rw [Nat.mod_add_div] at r
  have hv := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    ((Nat.ModEq.add_left_cancel' _ (l.symm.trans r)).of_dvd ha)
  rw [sq]
  apply joinMod hu
  have hv' : n / Q % Q ≡ m / Q % Q [MOD a] :=
    ((Nat.mod_modEq _ Q).of_dvd ha).trans (hv.trans ((Nat.mod_modEq _ Q).of_dvd ha).symm)
  exact joinEq hv' hs

lemma third_recover (hQ : 0 < Q) (huv : n ≡ m [MOD Q ^ 2]) (hb : A Q n = A Q m) :
    n ≡ m [MOD Q ^ 3] := by
  have l := A_shift hQ (n % Q ^ 2) (n / Q ^ 2)
  have r := A_shift hQ (m % Q ^ 2) (m / Q ^ 2)
  rw [Nat.mod_add_div, hb, show n % Q ^ 2 = m % Q ^ 2 from huv] at l
  rw [Nat.mod_add_div] at r
  rw [show Q ^ 3 = Q ^ 2 * Q by ring]
  exact joinMod huv (Nat.ModEq.add_left_cancel' _ (l.symm.trans r))

theorem recover (hq : Squarefree Q) (h6 : Q.Coprime 6) (hd : 0 < d) (hp : 0 < P)
    (hA : A Q n = A Q m) (hT : T Q P n = T Q P m) (hB : B Q d n = B Q d m)
    (hC : C Q d n = C Q d m) (hs : slots Q P (level Q d) n = slots Q P (level Q d) m) :
    n ≡ m [MOD Q ^ 3] := by
  have hQ := Nat.pos_of_ne_zero hq.ne_zero
  have ha := level_dvd Q d
  have hac : (level Q d).Coprime d := Nat.coprime_div_gcd_of_squarefree hq hd.ne'
  have h2 : (level Q d).Coprime 2 := h6.of_dvd ha (by decide)
  have h3 : (level Q d).Coprime 3 := h6.of_dvd ha (by decide)
  have h := C_read hQ d n
  rw [hC] at h
  have hc := (Nat.ModEq.add_left_cancel' _ (h.symm.trans (C_read hQ d m))).of_dvd ha
  have hu := Nat.ModEq.cancel_left_of_coprime
    (h3.mul_right (hac.pow_right 2)).gcd_eq_one hc
  have hu' := first_recover hp ha hu hT (congrArg Prod.fst hs)
  exact third_recover hQ (second_recover hQ ha (h2.mul_right hac) hu' hB
    (congrArg Prod.snd hs)) hA

/-- Fixed bins and the affine label leave at most `(g / P + 1) g` starts
in a full period. The shift to the anchor is unrestricted. -/
theorem multiplicity (hq : Squarefree Q) (h6 : Q.Coprime 6) (hd : 0 < d) (hp : 0 < P)
    (s : Finset ℕ) (z : ℕ) (hs : ∀ x ∈ s, x < Q ^ 3)
    (same : ∀ x ∈ s, ∀ y ∈ s,
      A Q (x + z) = A Q (y + z) ∧ T Q P (x + z) = T Q P (y + z) ∧
      B Q d (x + z) = B Q d (y + z) ∧ C Q d (x + z) = C Q d (y + z)) :
    s.card ≤ (common Q d / P + 1) * common Q d := by
  let b := range (common Q d / P + 1) ×ˢ range (common Q d)
  have hb : b.card = (common Q d / P + 1) * common Q d := by simp [b]
  rw [← hb]
  apply card_le_card_of_injOn (fun x => slots Q P (level Q d) (x + z))
  · intro x _
    exact slots_mem (Nat.pos_of_ne_zero hq.ne_zero) (common_mul_level Q d) P (x + z)
  · intro x hx y hy e
    obtain ⟨hA, hT, hB, hC⟩ := same x hx y hy
    exact (Nat.ModEq.add_right_cancel' z (recover hq h6 hd hp hA hT hB hC e)).eq_of_lt_of_lt
      (hs x hx) (hs y hy)

/-- The sharp integer multiplicity gives the factor `2/M` in the residue fraction. -/
theorem multiplicity_cost (hQ : 0 < Q) (d P : ℕ) :
    ((common Q d / P + 1) * common Q d) * massCost Q P (level Q d) ≤ 2 * Q ^ 3 := by
  have h : (common Q d / P + 1) * min P (common Q d) ≤ 2 * common Q d := by
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_left _ (min_le_left _ _)).trans
      (Nat.div_mul_le_self _ _)) (min_le_right _ _)
  unfold massCost
  rw [div_level hQ]
  calc
    _ = ((common Q d / P + 1) * min P (common Q d)) *
        (common Q d * Q * level Q d ^ 2) := by ring
    _ ≤ (2 * common Q d) * (common Q d * Q * level Q d ^ 2) := Nat.mul_le_mul_right _ h
    _ = 2 * Q * (common Q d * level Q d) ^ 2 := by ring
    _ = 2 * Q ^ 3 := by rw [common_mul_level]; ring

#print axioms recover
#print axioms multiplicity
#print axioms multiplicity_cost

end Erdos1183.CubicLabel
