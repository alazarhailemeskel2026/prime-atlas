import S17CertProfile
import S17CertTables
import S17Radial
set_option autoImplicit false
set_option Elab.async false
namespace Cube.S17
open Cube.Optimal (allN allN_ok pushCase noCases describes poly poly_eq)

private def correctData (i : Nat) : Prop :=
  let z := (i : Int) - 8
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

private theorem dataOK : ∀ i, i < 27 → correctData i :=
  pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (pushCase (noCases (p := correctData)) correctData_0) correctData_1) correctData_2) correctData_3) correctData_4) correctData_5) correctData_6) correctData_7) correctData_8) correctData_9) correctData_10) correctData_11) correctData_12) correctData_13) correctData_14) correctData_15) correctData_16) correctData_17) correctData_18) correctData_19) correctData_20) correctData_21) correctData_22) correctData_23) correctData_24) correctData_25) correctData_26

private theorem finished (a b c d e : Nat) (total : a+b+c+d+e=16) :
    checkN a b c d e = true := by
  have p := allN_ok 16 _ checkedRows a (by omega)
  have q := allN_ok (16-a) _ p b (by omega)
  unfold checkAB at q
  have r := allN_ok (16-a-b) _ q c (by omega)
  have s := allN_ok (16-a-b-c) _ r d (by omega)
  rw [show e = 16 - a - b - c - d by omega]
  exact s

private theorem plus (a b c d e f : Int) (h : a-b-c-d-e ≤ f) :
    a ≤ b+c+d+e+f := by omega

private theorem allowed (a b c d e : Nat) (had : admitted a b c d e) :
    allowedN a b c d e = true := by
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := had
  have h3 : 6379 ≤ 330*b+540*c+645*d+645*e := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add]
    exact p3
  have h4 : 2947 ≤ 126*c+301*d+1001*e := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add]
    exact p4
  simp only [allowedN, Bool.and_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,h3⟩,h4⟩,?_⟩,?_⟩
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add]
    exact p1
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add]
    exact p2
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_ediv,Int.natCast_sub h3]
    exact plus _ _ _ _ _ _ p5
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_ediv,Int.natCast_sub h4]
    exact plus _ _ _ _ _ _ p6

private theorem margin (x y : Int)
    (h : 2*17358*96000 + 1 + 17*256000000000 + 24480*(68*y*y+22500) ≤
      17*(x+1000000000*16*16) + 24480*(2550*y)) :
    2 * 17358 * 96000 < 17*x - 24480*(68*y*y - 2550*y + 22500) := by omega

private theorem natRow (a b c d e : Nat) (z : Int) (total : a+b+c+d+e=16)
    (hz : z = 3*(a:Int) + 2*b + c - e) (had : admitted a b c d e) :
    -8 ≤ z ∧ z ≤ 18 ∧ 2 * 17358 * 96000 < scoreRow z (coeffA z) (coeffW z) a b c d e := by
  have test := finished a b c d e total
  simp only [checkN,allowed a b c d e had,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Nat.ble_eq] at test
  let i := 3*a + 2*b + c + 8 - e
  obtain ⟨⟨lv,hi⟩,eval⟩ := test
  have ii : i < 27 := by unfold i;omega
  have zi : (i:Int) - 8 = z := by unfold i; omega
  have hh : ((28 - i : Nat):Int) = 20-z := by omega
  have hs := dataOK i ii
  simp only [correctData, zi] at hs
  have ev := poly_eq _ _ _ hs a b c d e
  have counts : (a:Int)+b+c+d+e=16 := by omega
  rw [counts] at ev
  refine ⟨by omega, by omega, ?_⟩
  change passesN a b c d e i = true at eval
  unfold passesN at eval
  simp only [Nat.ble_eq] at eval
  have cv := Int.ofNat_le.mpr eval
  simp only [Int.natCast_add,Int.natCast_mul,hh,ev] at cv
  exact margin _ _ cv

theorem rowCheck (a b c d e z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (total : a+b+c+d+e = 16) (hz : z = 3*a + 2*b + c - e) (had : admitted a b c d e) :
    -8 ≤ z ∧ z ≤ 18 ∧ 2 * 17358 * 96000 < scoreRow z (coeffA z) (coeffW z) a b c d e := by
  have tN : a.toNat+b.toNat+c.toNat+d.toNat+e.toNat=16 := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd,Int.toNat_of_nonneg he]
    exact total
  have t := natRow a.toNat b.toNat c.toNat d.toNat e.toNat z tN
  simp only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, Int.toNat_of_nonneg hc,
    Int.toNat_of_nonneg hd, Int.toNat_of_nonneg he] at t
  exact t hz had

#print axioms rowCheck
end Cube.S17
