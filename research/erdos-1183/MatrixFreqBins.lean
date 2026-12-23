import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite bins and interval counting

For N equally spaced frequencies, an interval of length A before taking
residues meets at most 1+A/P relevant unit bins. Each contains at most
1+N/A sample points. The two-level diameter estimate below will also
control all arcs used in residue-class Fourier estimates.
-/

set_option autoImplicit false

namespace MatrixFreq
noncomputable section
open Finset

variable {N : ℕ}

theorem integer_diameter (A : Finset ℤ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i ∈ A, ∀ j ∈ A, (i : ℝ) - j ≤ u) :
    (A.card : ℝ) ≤ u + 1 := by
  by_cases ha : A.Nonempty
  · let a := A.min' ha
    let b := A.max' ha
    have ha' : a ∈ A := A.min'_mem ha
    have hb' : b ∈ A := A.max'_mem ha
    have ab : a ≤ b := A.min'_le _ hb'
    have sub : A ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨A.min'_le i hi,A.le_max' i hi⟩
    have hc : ((Icc a b).card : ℝ) = (b : ℝ)+1-a := by
      exact_mod_cast Int.card_Icc_of_le a b (show a ≤ b+1 by omega)
    apply le_trans (Nat.cast_le.mpr (card_le_card sub))
    rw [hc]
    linarith [h b hb' a ha']
  · rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
    positivity

theorem two_diameters (S : Finset (Fin N)) (q : Fin N → ℤ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ i ∈ S, ∀ j ∈ S, (q i : ℝ) - q j ≤ u)
    (h' : ∀ i ∈ S, ∀ j ∈ S, q i = q j → (i.val : ℝ) - j.val ≤ v) :
    (S.card : ℝ) ≤ (u + 1) * (v + 1) := by
  have hc : ((S.image q).card : ℝ) ≤ u + 1 := by
    apply integer_diameter _ hu
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact h i hi j hj
  rw [card_eq_sum_card_image q S, Nat.cast_sum]
  calc
    _ ≤ ∑ _a ∈ S.image q, (v + 1) := by
      apply sum_le_sum
      intro a _
      let f := fun i : Fin N => (i.val : ℤ)
      have inj : Function.Injective f := fun x y hxy =>
        Fin.ext (Int.ofNat_injective hxy)
      rw [← card_image_of_injective _ inj]
      apply integer_diameter _ hv
      intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      obtain ⟨hxs,hxq⟩ := mem_filter.mp hx
      obtain ⟨hys,hyq⟩ := mem_filter.mp hy
      simpa only [f,Int.cast_natCast] using h' x hxs y hys (hxq.trans hyq.symm)
    _ = ((S.image q).card : ℝ) * (v + 1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem grid_unit (i : Fin N) : 0 ≤ (i.val : ℝ)/N ∧ (i.val : ℝ)/N ≤ 1 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  exact ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)⟩

/-- Each residue has at most four times the uniform mass, with no condition
on the phase at a grid boundary. -/
theorem bin_count {P : ℕ} {A : ℝ} (hP : 0 < P) (ha : (P:ℝ) ≤ A)
    (hn : A ≤ (N:ℝ)) (b : ℤ) :
    (((univ.filter fun i : Fin N => ⌊((i.val:ℝ) / N) * A⌋ % (P:ℤ) = b).card : ℝ))
      ≤ (4 / P) * N := by
  let z := fun i : Fin N => ((i.val : ℝ) / N) * A
  let q := fun i : Fin N => ⌊z i⌋ / (P : ℤ)
  let S := univ.filter fun i : Fin N => ⌊z i⌋ % (P : ℤ) = b
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  have ha' := lt_of_lt_of_le hp ha
  have hn' := lt_of_lt_of_le ha' hn
  have E (i : Fin N) (hi : i ∈ S) : (b : ℝ) + P*(q i : ℝ) = ⌊z i⌋ := by
    have e : b + (P : ℤ) * q i = ⌊z i⌋ := by
      rw [← (mem_filter.mp hi).2]
      exact Int.emod_add_mul_ediv _ _
    exact_mod_cast e
  have hcard : (S.card : ℝ) ≤ (A / P + 1) * ((N : ℝ) / A + 1) := by
    apply two_diameters S q (by positivity) (by positivity)
    · intro i hi j hj
      have hu : (⌊z i⌋ : ℝ) ≤ A := by
        apply (Int.floor_le _).trans
        exact mul_le_of_le_one_left ha'.le (grid_unit i).2
      have hl : (0:ℝ) ≤ ⌊z j⌋ := by
        have h₀ : 0 ≤ ⌊z j⌋ := Int.floor_nonneg.mpr (mul_nonneg (grid_unit j).1 ha'.le)
        exact_mod_cast h₀
      rw [le_div_iff₀ hp]
      linarith only [hu,hl,E i hi,E j hj]
    · intro i hi j hj hij
      have e : (⌊z i⌋ : ℝ) = ⌊z j⌋ := by rw [← E i hi,← E j hj,hij]
      have ez : z i - z j ≤ 1 := by
        linarith only [Int.lt_floor_add_one (z i),e,Int.floor_le (z j)]
      rw [le_div_iff₀ ha']
      calc
        _ = (z i-z j) * N := by dsimp [z]; field_simp
        _ ≤ _ := mul_le_of_le_one_left hn'.le ez
  apply hcard.trans
  have hu : A / P + 1 ≤ 2 * (A / P) := by linarith [(one_le_div hp).mpr ha]
  have hv : (N : ℝ) / A + 1 ≤ 2 * ((N : ℝ) / A) := by linarith [(one_le_div ha').mpr hn]
  apply (mul_le_mul hu hv (by positivity) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

#print axioms bin_count
end
end MatrixFreq
