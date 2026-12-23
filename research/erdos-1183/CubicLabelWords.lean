import CubicLabelThree
import MatrixLabelCost
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Word complexity of the two carries

The cubic has an integral leading coefficient in mesh units, so only
three real residual coordinates are needed. Two coordinates suffice for
the affine floor. The affine comparison theorem counts all the joint
carry patterns, including ties, on arbitrary families of progressions.
The bins and the carries determine the full pair of words, and for
squarefree Q they also determine the divisor.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel
open Finset MatrixLabel

def pair (Q P n : ℕ) : ℕ × ℕ := (A Q n, T Q P n)

def coeffs (Q P n d : ℕ) : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ :=
  ((A Q n, B Q d n, C Q d n), D Q d, T Q P n, T Q P d)

def residual (Q P L n d : ℕ) : (Fin L → ℕ) × (Fin L → ℕ) :=
  (fun z => carry Q d n z, fun z => affineCarry Q P d n z)

def floorLoss (L t : ℕ) : ℕ := (t + 1) * (2 * (L * (2 * radius L + 1)) + 1) ^ t

def wordLoss (L : ℕ) : ℕ := floorLoss L 3 * floorLoss L 2

variable {α : Type*} {Q P L n m d e : ℕ}

/-- Exact integer reading of a nonnegative rational. -/
lemma floor_div (n q : ℕ) : ⌊(n : ℝ) / q⌋ = (↑(n / q) : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_div]

noncomputable section

def coeffPoint (Q n d : ℕ) (t : Fin 3) : ℝ :=
  if t = 0 then ((num Q n % Q ^ 2 : ℕ) : ℝ) / (Q ^ 2 : ℕ)
  else if t = 1 then ((lin Q d n % Q ^ 2 : ℕ) : ℝ) / (Q ^ 2 : ℕ)
  else ((quad Q d n % Q ^ 2 : ℕ) : ℝ) / (Q ^ 2 : ℕ)

def affinePoint (Q P n d : ℕ) (t : Fin 2) : ℝ :=
  if t = 0 then ((P * n % Q : ℕ) : ℝ) / Q else ((P * d % Q : ℕ) : ℝ) / Q

def coeffForm (z : ℕ) (x : Fin 3 → ℝ) : ℝ := x 0 + z * x 1 + (z : ℝ) ^ 2 * x 2

def affineForm (z : ℕ) (x : Fin 2 → ℝ) : ℝ := x 0 + z * x 1

lemma coeffForm_affine (z : ℕ) : IsAffine (coeffForm z) := by
  intro x y t
  simp only [coeffForm, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

lemma affineForm_affine (z : ℕ) : IsAffine (affineForm z) := by
  intro x y t
  simp only [affineForm, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

lemma coeffForm_floor (Q n d z : ℕ) :
    ⌊coeffForm z (coeffPoint Q n d)⌋ = (carry Q d n z : ℤ) := by
  unfold carry
  rw [← floor_div]
  congr 1
  simp only [coeffForm, coeffPoint, if_true, if_false, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ← mul_div_assoc, ← add_div]

lemma affineForm_floor (Q P n d z : ℕ) :
    ⌊affineForm z (affinePoint Q P n d)⌋ = (affineCarry Q P d n z : ℤ) := by
  unfold affineCarry
  rw [← floor_div]
  congr 1
  simp only [affineForm, affinePoint, if_true, if_false, show (1 : Fin 2) ≠ 0 by decide,
    Nat.cast_add, Nat.cast_mul, ← mul_div_assoc, ← add_div]

end

/-- Every residual floor is compared against a fixed list of integers.
The start and step may vary over an infinite set. -/
theorem residual_cost (hQ : 0 < Q) (P L : ℕ) (U : α → Prop) (start step : α → ℕ) :
    Cost U (fun u => residual Q P L (start u) (step u)) (wordLoss L) := by
  have cubic : Cost U (fun u (z : Fin L) => carry Q (step u) (start u) z)
      (floorLoss L 3) := by
    have hc := Cost.floors (P := U) (fun z : Fin L => coeffForm z)
      (fun z => coeffForm_affine z) (fun u => coeffPoint Q (start u) (step u))
      (fun _ => 0) (radius L) (by
        intro u _ z
        rw [coeffForm_floor, sub_zero, abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast (carry_small hQ z.isLt (step u) (start u)).le)
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hc
    apply (hc.bound (regions_le _ _)).determines
    intro u _ v _ he
    funext z
    have h := congrFun he z
    rw [coeffForm_floor, coeffForm_floor] at h
    exact Int.ofNat.inj h
  have linear : Cost U (fun u (z : Fin L) => affineCarry Q P (step u) (start u) z)
      (floorLoss L 2) := by
    have hc := Cost.floors (P := U) (fun z : Fin L => affineForm z)
      (fun z => affineForm_affine z) (fun u => affinePoint Q P (start u) (step u))
      (fun _ => 0) (radius L) (by
        intro u _ z
        rw [affineForm_floor, sub_zero, abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast (affineCarry_small hQ z.isLt P (step u) (start u)).le)
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hc
    apply (hc.bound (regions_le _ _)).determines
    intro u _ v _ he
    funext z
    have h := congrFun he z
    rw [affineForm_floor, affineForm_floor] at h
    exact Int.ofNat.inj h
  exact cubic.pair linear

lemma gcd_cube (hq : Squarefree Q) (d : ℕ) : Q.gcd (d ^ 3) = Q.gcd d := by
  have hd := Nat.gcd_dvd_left Q (d ^ 3)
  have hs := hq.squarefree_of_dvd hd
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd hd ((hs.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0)).mp
      (Nat.gcd_dvd_right Q (d ^ 3)))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_pow (Nat.gcd_dvd_right _ _) (by decide))

lemma level_from_D (hq : Squarefree Q) (h : D Q d = D Q e) : level Q d = level Q e := by
  have he : d ^ 3 ≡ e ^ 3 [MOD Q] := h
  unfold level common
  rw [← gcd_cube hq d, ← gcd_cube hq e, Nat.gcd_comm Q, Nat.gcd_comm Q, he.gcd_eq]

theorem word_recovery (hq : Squarefree Q) (hp : 0 < P)
    (hc : coeffs Q P n d = coeffs Q P m e) (hr : residual Q P L n d = residual Q P L m e) :
    level Q d = level Q e ∧ ∀ z < L, pair Q P (n + z * d) = pair Q P (m + z * e) := by
  have hQ := Nat.pos_of_ne_zero hq.ne_zero
  simp only [coeffs, Prod.mk.injEq] at hc
  obtain ⟨⟨hA, hB, hC⟩, hD, hT, hTd⟩ := hc
  have hr₁ := congrArg Prod.fst hr
  have hr₂ := congrArg Prod.snd hr
  refine ⟨level_from_D hq hD, ?_⟩
  intro z hz
  have he₁ : carry Q d n z = carry Q e m z := congrFun hr₁ ⟨z,hz⟩
  have he₂ : affineCarry Q P d n z = affineCarry Q P e m z := congrFun hr₂ ⟨z,hz⟩
  have l₁ := sample_A hQ n d z
  have l₂ := sample_T hQ P n d z
  rw [he₁, hA, hB, hC, hD] at l₁
  rw [he₂, hT, hTd] at l₂
  exact Prod.ext
    ((l₁.trans (sample_A hQ m e z).symm).eq_of_lt_of_lt (Nat.mod_lt _ hQ) (Nat.mod_lt _ hQ))
    ((l₂.trans (sample_T hQ P m e z).symm).eq_of_lt_of_lt (T_lt hQ hp _) (T_lt hQ hp _))

/-- If the coefficient bins have a finite cover, so do all distinct words
together with their divisor. A representative may be chosen in any type. -/
theorem word_count (hq : Squarefree Q) (hp : 0 < P) (S : Finset α)
    (start step : α → ℕ) {b : ℕ}
    (hc : Cost (fun u => u ∈ S) (fun u => coeffs Q P (start u) (step u)) b)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, level Q (step u) = level Q (step v) →
      (∀ z < L, pair Q P (start u + z * step u) = pair Q P (start v + z * step v)) → u = v) :
    S.card ≤ b * wordLoss L := by
  classical
  have hr := residual_cost (Nat.pos_of_ne_zero hq.ne_zero) P L (fun u => u ∈ S) start step
  have hw : Cost (fun u => u ∈ S) id (b * wordLoss L) := by
    apply (hc.pair hr).determines
    intro u hu v hv he
    obtain ⟨h₁,h₂⟩ := word_recovery hq hp (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact hinj u hu v hv h₁ h₂
  simpa using hw.card_image S (fun _ hu => hu)

#print axioms residual_cost
#print axioms word_recovery
#print axioms word_count

end Erdos1183.CubicLabel
