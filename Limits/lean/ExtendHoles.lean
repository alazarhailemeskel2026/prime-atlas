import Extend
import HoleDefs
set_option autoImplicit false
namespace Cube

/- The parity extension bijects uncovered words with uncovered even words.
   Padding then gives a lower bound for any table, including repeated rows. -/

def parityCode (f : W 4 → W 14) : Code := fun i => appendParity (f i)

theorem parityCode_even (f : W 4 → W 14) : EvenCode (parityCode f) :=
  fun i => appendParity_even (f i)

theorem parityCode_distinct (f : W 4 → W 14) (inj : Function.Injective f) :
    Distinct (parityCode f) :=
  fun _ _ h => inj (W.cons.inj h).2

theorem appendParity_ball {n : Nat} (x y : W n) :
    ball (dist (appendParity x) (appendParity y)) = ball (dist x y) := by
  have p := dist_parity (appendParity x) (appendParity y)
  have px := appendParity_even x
  have py := appendParity_even y
  have v : dist x y ≤ dist (appendParity x) (appendParity y) ∧
      dist (appendParity x) (appendParity y) ≤ dist x y + 1 := by
    unfold appendParity
    rw [dist]
    split <;> constructor <;> omega
  have e : dist (appendParity x) (appendParity y) ≤ 4 ↔ dist x y ≤ 4 := by constructor <;> intro <;> omega
  unfold ball ind
  by_cases h : dist x y ≤ 4
  · rw [if_pos (e.mpr h),if_pos h]
  · rw [if_neg (fun q => h (e.mp q)),if_neg h]

theorem holes_parity (f : W 4 → W 14) : holes (parityCode f) = holes14 f := by
  unfold holes holes14
  rw [sum, ← sum_add]
  refine sum_congr ?_
  intro x
  have h : hole (parityCode f) (.cons false x) + hole (parityCode f) (.cons true x)
      = hole (parityCode f) (appendParity x) := by
    by_cases hv : wt x % 2 = 1
    · have hm : ¬ wt (.cons false x) % 2 = 0 := by simp [wt,Bool.toNat,hv]
      have hb : hole (parityCode f) (.cons false x) = 0 := by simp [hole,ind,hm]
      rw [hb,Int.zero_add]
      simp only [appendParity, decide_eq_true hv]
    · have hm : ¬ wt (.cons true x) % 2 = 0 := by simp [wt,Bool.toNat]; omega
      have hb : hole (parityCode f) (.cons true x) = 0 := by simp [hole,ind,hm]
      rw [hb,Int.add_zero]
      simp only [appendParity, decide_eq_false hv]
  rw [h]
  simp only [hole, mass, parityCode, appendParity_even, true_and, appendParity_ball]

theorem holes14_padding (f g : W 4 → W 14) (sub : ∀ i, ∃ j, g j = f i) :
    holes14 g ≤ holes14 f := by
  refine sum_le ?_
  intro x
  by_cases hg : sum 4 (fun j => ball (dist x (g j))) = 0
  · have hf : sum 4 (fun i => ball (dist x (f i))) = 0 := by
      have each : ∀ i, ball (dist x (f i)) = 0 := by
        intro i
        obtain ⟨j,hj⟩ := sub i
        have v := term_le_sum (f := fun k => ball (dist x (g k))) (fun _ => ind_nonneg) j
        rw [hj,hg] at v
        exact Int.le_antisymm v ind_nonneg
      rw [sum_congr each, sum_const, Int.mul_zero]
    simp only [ind,hf,hg,if_true,Int.le_refl]
  · simp only [ind,hg,if_false]
    split <;> decide

theorem extendHoles (m : Int) (h : ∀ C : Code, EvenCode C → Distinct C → m ≤ holes C)
    (f : W 4 → W 14) : m ≤ holes14 f := by
  obtain ⟨g,inj,sub⟩ := Padding.extend f
  have v := h (parityCode g) (parityCode_even g) (parityCode_distinct g inj)
  rw [holes_parity] at v
  exact Int.le_trans v (holes14_padding f g sub)

#print axioms Cube.extendHoles
end Cube

