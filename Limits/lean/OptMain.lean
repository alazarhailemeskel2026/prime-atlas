import OptProof
import OptCheck
import OptRead
import OptCharge
import OptPrice
import OptRadial
import OptCount
import OptPadding
import ExtendSimplex
set_option autoImplicit false
set_option Elab.async false
namespace Cube.Optimal

private theorem deltaBounds (a b c d e z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (total : a+b+c+d+e = 15) (hz : z = 3*a + 2*b + c - e)
    (first : 4317 ≤ 715*a + 715*b + 595*c + 420*d + 210*e)
    (second : 8750 ≤ 330*b + 666*c + 946*d + 1221*e) :
    -9 ≤ z ∧ z ≤ 18 := by
  have lo : -9 ≤ z := by
    have r := Int.le_trans first (show
        715*a + 715*b + 595*c + 420*d + 210*e ≤ 420*15 + 210*z from by
      rw [←total,hz]
      clear total hz first second
      omega)
    clear total hz first second
    omega
  have hi : z ≤ 18 := by
    have r := Int.le_trans second (show
        330*b + 666*c + 946*d + 1221*e ≤ 999*15 - 333*z from by
      rw [←total,hz]
      clear total hz first second
      omega)
    clear total hz first second
    omega
  exact ⟨lo,hi⟩

private theorem localDelta (C : Code) (he : EvenCode C) (hd : Distinct C)
    (hh : holes C ≤ 688) (i : W 4) : -9 ≤ delta C i ∧ delta C i ≤ 18 := by
  obtain ⟨s,z⟩ := counts C he hd i
  obtain ⟨r,t⟩ := radial C he hd hh i
  exact deltaBounds _ _ _ _ _ _ (countNonneg C i _) (countNonneg C i _) (countNonneg C i _)
    (countNonneg C i _) (countNonneg C i _) s z r t

private theorem localPrice (C : Code) (he : EvenCode C) (hd : Distinct C)
    (hh : holes C ≤ 688) (i : W 4) :
    720720 * (1176000000 + ind (count C i 8 ≠ 15) + 156000 * gramTerm C i) ≤
      1200000 * sum 4 (charge C i) + 720720 * correction C coeffL i := by
  obtain ⟨lo,hi⟩ := localDelta C he hd hh i
  obtain ⟨s,z⟩ := counts C he hd i
  obtain ⟨r,t⟩ := radial C he hd hh i
  have w := rowCheck _ _ _ _ _ _ (countNonneg C i _) (countNonneg C i _) (countNonneg C i _)
    (countNonneg C i _) (countNonneg C i _) s z r t
  have bound := priceBound C he hd i _ _ _ _ (chords lo hi) (weights lo hi)
  rw [readPrice C he hd i _ _ (symmetry lo hi)] at bound
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add_right w _) (show (0:Int) ≤ 720720 by decide)) bound

private theorem globalPrice (C : Code) (he : EvenCode C) (hd : Distinct C)
    (hh : holes C ≤ 688) :
    720720 * (18816000000 + sum 4 (fun i => ind (count C i 8 ≠ 15))) ≤
      1200000 * (2 * 720720 * (7152 + holes C)) := by
  have all := sum_le (localPrice C he hd hh)
  have nil : sum 4 (correction C coeffL) = 0 := cancel C he hd coeffL zero
  have pos := gram C he hd (fun i => Int.le_trans (localDelta C he hd hh i).2 (by decide))
  rw [mul_sum,sum_add,sum_add,sum_const,mul_sum,
    sum_add,mul_sum,totalCharge C he hd,mul_sum,nil] at all
  omega

theorem optimal (C : Code) (he : EvenCode C) (hd : Distinct C) :
    688 ≤ holes C := by
  by_cases hh : holes C ≤ 688
  · have g := globalPrice C he hd hh
    have nn : (0:Int) ≤ sum 4 (fun i => ind (count C i 8 ≠ 15)) := sum_nonneg (fun _ => ind_nonneg)
    omega
  · omega

theorem rigidity (C : Code) (he : EvenCode C) (hd : Distinct C)
    (hh : holes C ≤ 688) : Simplex.Equidistant C := by
  intro i j ne
  have g := globalPrice C he hd hh
  have le := term_le_sum (f := fun k => ind (count C k 8 ≠ 15)) (fun _ => ind_nonneg) i
  have h : count C i 8 = 15 := by
    apply Decidable.byContradiction
    intro nh
    rw [show ind (count C i 8 ≠ 15) = 1 from if_pos nh] at le
    omega
  exact pure C he hd i h j ne

theorem lower14 (f : W 4 → W 14) : 688 ≤ holes14 f := extendHoles 688 optimal f

theorem equality14 (f : W 4 → W 14) :
    holes14 f = 688 ↔ Simplex.Equidistant (parityCode f) := by
  constructor
  · intro h
    have inj := noRepeats lower14 f (by omega)
    exact rigidity _ (parityCode_even f) (parityCode_distinct f inj) (by rw [holes_parity,h]; decide)
  · intro h
    rw [← holes_parity]
    exact Simplex.exactHoles _ (parityCode_even _) h

/-- Removing the parity bit turns eight into either seven or eight. -/
theorem characterize14 (f : W 4 → W 14) :
    holes14 f = 688 ↔ ∀ i j, i ≠ j → dist (f i) (f j) = 7 ∨ dist (f i) (f j) = 8 := by
  have e (i j : W 4) : dist (parityCode f i) (parityCode f j) = 8 ↔
      dist (f i) (f j) = 7 ∨ dist (f i) (f j) = 8 := by
    have p : dist (parityCode f i) (parityCode f j) % 2 = 0 := by
      rw [dist_parity]
      have := parityCode_even f i
      have := parityCode_even f j
      omega
    have adj : dist (f i) (f j) ≤ dist (parityCode f i) (parityCode f j) ∧
        dist (parityCode f i) (parityCode f j) ≤ dist (f i) (f j) + 1 := by
      unfold parityCode appendParity
      rw [dist]
      split <;> constructor <;> omega
    constructor <;> intro <;> omega
  rw [equality14]
  exact ⟨fun h i j ne => (e i j).mp (h i j ne), fun h i j ne => (e i j).mpr (h i j ne)⟩

#print axioms characterize14
#print axioms optimal
#print axioms rigidity
#print axioms lower14
#print axioms equality14
end Cube.Optimal
