import OptPoly
import OptPartition
import OptProfile
set_option autoImplicit false
set_option Elab.async false
namespace Cube.Optimal

private def correctData (i : Nat) : Prop :=
  let z := (i : Int) - 9
  describes (data i) (fun a => coeffA z a - q a * K z a) (coeffW z)

private instance (i : Nat) : Decidable (correctData i) := by
  unfold correctData
  infer_instance

private theorem correctData_0 : correctData 0 := by decide +kernel
private theorem correctData_1 : correctData 1 := by decide +kernel
private theorem correctData_2 : correctData 2 := by decide +kernel
private theorem correctData_3 : correctData 3 := by decide +kernel
private theorem correctData_4 : correctData 4 := by decide +kernel
private theorem correctData_5 : correctData 5 := by decide +kernel
private theorem correctData_6 : correctData 6 := by decide +kernel
private theorem correctData_7 : correctData 7 := by decide +kernel
private theorem correctData_8 : correctData 8 := by decide +kernel
private theorem correctData_9 : correctData 9 := by decide +kernel
private theorem correctData_10 : correctData 10 := by decide +kernel
private theorem correctData_11 : correctData 11 := by decide +kernel
private theorem correctData_12 : correctData 12 := by decide +kernel
private theorem correctData_13 : correctData 13 := by decide +kernel
private theorem correctData_14 : correctData 14 := by decide +kernel
private theorem correctData_15 : correctData 15 := by decide +kernel
private theorem correctData_16 : correctData 16 := by decide +kernel
private theorem correctData_17 : correctData 17 := by decide +kernel
private theorem correctData_18 : correctData 18 := by decide +kernel
private theorem correctData_19 : correctData 19 := by decide +kernel
private theorem correctData_20 : correctData 20 := by decide +kernel
private theorem correctData_21 : correctData 21 := by decide +kernel
private theorem correctData_22 : correctData 22 := by decide +kernel
private theorem correctData_23 : correctData 23 := by decide +kernel
private theorem correctData_24 : correctData 24 := by decide +kernel
private theorem correctData_25 : correctData 25 := by decide +kernel
private theorem correctData_26 : correctData 26 := by decide +kernel
private theorem correctData_27 : correctData 27 := by decide +kernel

private theorem dataOK : ∀ i, i < 28 → correctData i :=
  pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (noCases (p := correctData)) correctData_0) correctData_1) correctData_2) correctData_3) correctData_4) correctData_5) correctData_6) correctData_7) correctData_8) correctData_9) correctData_10) correctData_11) correctData_12) correctData_13) correctData_14) correctData_15) correctData_16) correctData_17) correctData_18) correctData_19) correctData_20) correctData_21) correctData_22) correctData_23) correctData_24) correctData_25) correctData_26) correctData_27

private theorem finished (a b c d e : Nat) (total : a+b+c+d+e=15) :
    checkN a b c d e = true := by
  have p := allN_ok 15 _ checkedRows a (by omega)
  have q := allN_ok (15-a) _ p b (by omega)
  unfold checkAB at q
  have r := allN_ok (15-a-b) _ q c (by omega)
  have s := allN_ok (15-a-b-c) _ r d (by omega)
  rw [show e = 15 - a - b - c - d by omega]
  exact s

private theorem squareAbs (i : Nat) :
    (624000 * (((i-9)+(9-i):Nat):Int) * (((i-9)+(9-i):Nat):Int)) =
    624000 * ((i:Int)-9) * ((i:Int)-9) := by
  by_cases p : 9 ≤ i
  · rw [show (((i-9)+(9-i):Nat):Int) = (i:Int)-9 by omega]
  · rw [show (((i-9)+(9-i):Nat):Int) = -((i:Int)-9) by omega,Int.mul_neg 624000,Int.neg_mul_neg]

theorem rowCheck (a b c d e z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (total : a+b+c+d+e = 15) (hz : z = 3*a + 2*b + c - e)
    (first : 4317 ≤ 715*a + 715*b + 595*c + 420*d + 210*e)
    (second : 8750 ≤ 330*b + 666*c + 946*d + 1221*e) :
    1176000000 + ind (d ≠ 15) ≤ scoreRow z (coeffA z) (coeffW z) a b c d e := by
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
  let i := (z + 9).toNat
  have ii : i < 28 := by unfold i; omega
  have zi : (i:Int) - 9 = z := by unfold i; omega
  have raw : 3*a.toNat + 2*b.toNat + c.toNat + 9 - e.toNat = i := by
    have r : 3*a.toNat + 2*b.toNat + c.toNat + 9 = i + e.toNat := by
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,
        Int.toNat_of_nonneg hc,Int.toNat_of_nonneg he]
      omega
    rw [r,Nat.add_sub_cancel]
  have totNat : a.toNat+b.toNat+c.toNat+d.toNat+e.toNat=15 := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd,Int.toNat_of_nonneg he]
    exact total
  have hs := dataOK i ii
  simp only [correctData, zi] at hs
  have ev := poly_eq _ _ _ hs a.toNat b.toNat c.toNat d.toNat e.toNat
  simp only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, Int.toNat_of_nonneg hc,
    Int.toNat_of_nonneg hd, Int.toNat_of_nonneg he, total] at ev
  have t := finished a.toNat b.toNat c.toNat d.toNat e.toNat totNat
  have first' : Nat.ble 4317
      (715*a.toNat + 715*b.toNat + 595*c.toNat + 420*d.toNat + 210*e.toNat) = true := by
    rw [Nat.ble_eq]
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd,Int.toNat_of_nonneg he]
    exact first
  have second' : Nat.ble 8750
      (330*b.toNat + 666*c.toNat + 946*d.toNat + 1221*e.toNat) = true := by
    rw [Nat.ble_eq]
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd,Int.toNat_of_nonneg he]
    exact second
  simp only [checkN,first',second',Bool.not_true,Bool.false_or,Nat.ble_eq,raw] at t
  have converted := Int.ofNat_le.mpr t
  change ((226176000000 + (if d.toNat = 15 then 0 else 1) +
    624000 * ((i - 9) + (9 - i)) * ((i - 9) + (9 - i)) : Nat) : Int) ≤
    (poly (data i) a.toNat b.toNat c.toNat d.toNat e.toNat : Int) at converted
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
      show ((624000:Nat):Int) = 624000 from rfl,squareAbs,zi,ev] at converted
  have id : ((if d.toNat = 15 then 0 else 1 : Nat) : Int) = ind (d ≠ 15) := by
    by_cases h : d = 15
    · simp [h,ind]
    · have h' : d.toNat ≠ 15 := by
        intro e
        apply h
        rw [← Int.toNat_of_nonneg hd,e]
        rfl
      simp [h,h',ind]
  rw [id] at converted
  unfold scoreRow
  omega

#print axioms dataOK
#print axioms rowCheck
end Cube.Optimal
