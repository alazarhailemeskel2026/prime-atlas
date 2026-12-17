import S17PadInput
import S17Defs
set_option autoImplicit false
namespace Cube.S17

def parityTable (g : Ix → W 14) : Code := fun i => appendParity (g i)

/-- Exactly one of the two parity bits contributes, and it preserves
    membership in the radius-four ball of each row. -/
theorem holesParity (g : Ix → W 14) :
    holes (parityTable g) =
    sum 14 (fun x => ind (s17 (fun i => ball (dist x (g i))) = 0)) := by
  unfold holes
  rw [sum, ← sum_add]
  refine sum_congr ?_
  intro x
  have h : hole (parityTable g) (.cons false x) + hole (parityTable g) (.cons true x)
      = hole (parityTable g) (appendParity x) := by
    by_cases hv : wt x % 2 = 1
    · have hm : ¬ wt (.cons false x) % 2 = 0 := by simp [wt,Bool.toNat,hv]
      have hb : hole (parityTable g) (.cons false x) = 0 := by simp [hole,ind,hm]
      rw [hb,Int.zero_add]
      simp only [appendParity, decide_eq_true hv]
    · have hm : ¬ wt (.cons true x) % 2 = 0 := by simp [wt,Bool.toNat]; omega
      have hb : hole (parityTable g) (.cons true x) = 0 := by simp [hole,ind,hm]
      rw [hb,Int.add_zero]
      simp only [appendParity, decide_eq_false hv]
  rw [h]
  simp only [hole, mass, parityTable, appendParity_even, true_and, appendParity_ball]

/-- A quantitative bound on seventeen distinct even centers transfers to
    every shorter list, including an empty list and repeated words. -/
theorem listTransfer (m : Int)
    (bound : ∀ (C : Code), EvenCode C → Distinct C → m ≤ holes C)
    (L : List (W 14)) (h : L.length ≤ 17) : m ≤ listHoles L := by
  obtain ⟨g,hg,sub⟩ := padList L h
  have ev : EvenCode (parityTable g) := fun i => appendParity_even (g i)
  have hd : Distinct (parityTable g) := fun _ _ e => hg (W.cons.inj e).2
  have v := bound (parityTable g) ev hd
  rw [holesParity] at v
  apply Int.le_trans v
  unfold listHoles
  apply sum_le
  intro x
  by_cases miss : s17 (fun i => ball (dist x (g i))) = 0
  · have e : ∀ y ∈ L, 5 ≤ dist x y := by
      intro y hy
      obtain ⟨j,hj⟩ := sub y hy
      have u := term_le_s17 (f := fun i => ball (dist x (g i))) (fun _ => ind_nonneg) j
      rw [hj,miss] at u
      unfold ball ind at u
      split at u <;> omega
    rw [show ind (s17 (fun i => ball (dist x (g i))) = 0) = 1 from if_pos miss,
        show ind (∀ y ∈ L, 5 ≤ dist x y) = 1 from if_pos e]
    exact Int.le_refl _
  · rw [show ind (s17 (fun i => ball (dist x (g i))) = 0) = 0 from if_neg miss]
    exact ind_nonneg

theorem noListHoles (L : List (W 14))
    (cover : ∀ x : W 14, ∃ y, y ∈ L ∧ dist x y ≤ 4) : listHoles L = 0 := by
  have z (x : W 14) : ind (∀ y ∈ L, 5 ≤ dist x y) = 0 := by
    obtain ⟨y,hy,d⟩ := cover x
    refine if_neg ?_
    intro miss
    have := miss y hy
    omega
  rw [listHoles, sum_congr z, sum_const, Int.mul_zero]

/-- The radius-four covering number of the 14-cube is at least 18
    if all seventeen-center codes miss at least 56 even words. -/
theorem coveringTransfer
    (impossible : ∀ (C : Code), EvenCode C → Distinct C → 56 ≤ holes C)
    (L : List (W 14))
    (cover : ∀ x : W 14, ∃ y, y ∈ L ∧ dist x y ≤ 4) : 18 ≤ L.length := by
  by_cases h : L.length ≤ 17
  · have lo := listTransfer 56 impossible L h
    rw [noListHoles L cover] at lo
    omega
  · omega

end Cube.S17
#print axioms Cube.S17.holesParity
#print axioms Cube.S17.listTransfer
#print axioms Cube.S17.coveringTransfer
