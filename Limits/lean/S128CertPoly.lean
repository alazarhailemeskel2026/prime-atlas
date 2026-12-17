import S128CertProfile
set_option autoImplicit false
set_option Elab.async false
namespace Cube.S17.Adv
open Cube.Optimal (Form poly describes poly_eq pushCase noCases)

/- In this certificate the signed coefficients require an offset of
   four billion. The more general evaluation proof supplies one billion.
   Increasing each linear and quadratic term by the remaining amount
   increases the polynomial by three billion times the squared row length. -/

private theorem linear (f : Nat → Int) (a b c d e : Int) :
    evalOne (fun r => f r + 1500000000) a b c d e =
      evalOne f a b c d e + 1500000000 * (a+b+c+d+e) := by
  simp only [evalOne,Int.mul_add]
  ac_rfl

private theorem quadratic (w : Nat → Nat → Int) (a b c d e : Int) :
    evalTwo (fun r s => w r s + 3000000000) a b c d e =
      evalTwo w a b c d e + 3000000000 * evalTwo (fun _ _ => 1) a b c d e := by
  simp only [evalTwo,Int.mul_add,Int.mul_one]
  ac_rfl

private theorem square (a b c d e : Int) :
    a+b+c+d+e + evalTwo (fun _ _ => 1) a b c d e = (a+b+c+d+e) * (a+b+c+d+e) := by
  simp only [evalTwo,Int.mul_one,Int.mul_add,Int.mul_sub,← Int.mul_assoc, Int.mul_comm]
  omega

private def correctData (i : Nat) : Prop :=
  let z := (i : Int) - 8
  let m := more i
  describes (data i) (fun a => coeffA z a - q a * K z a + 1500000000)
    (fun r s => coeffW z r s + 3000000000) ∧
  (m.u2 : Int) = coeffU z 2 ∧ (m.u4 : Int) = coeffU z 4 ∧
  (m.u6 : Int) = coeffU z 6 ∧ (m.u8 : Int) = coeffU z 8 ∧
  (m.u10 : Int) = coeffU z 10 ∧ (m.j : Int) = coeffJ z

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


theorem evaluate (i a b c d e : Nat) (z : Int)
    (hi : i < 28) (zi : (i:Int) - 8 = z) (total : (a:Int)+b+c+d+e=16) :
    (poly (data i) a b c d e : Int) =
      2 * evalOne (fun a => coeffA z a - q a * K z a) a b c d e +
      evalTwo (coeffW z) a b c d e + 1024000000000 ∧
    (uVal (more i) a b c d e : Int) = evalOne (coeffU z) a b c d e ∧
    ((more i).j : Int) = coeffJ z := by
  have hs := dataOK i hi
  simp only [correctData,zi] at hs
  obtain ⟨h,u,v,w,x,y,j⟩ := hs
  refine ⟨?_,?_,j⟩
  · have eq := poly_eq _ _ _ h a b c d e
    rw [linear (fun r => coeffA z r - q r * K z r),quadratic,total] at eq
    have sq := square a b c d e
    rw [total] at sq
    omega
  · simp only [uVal,Int.natCast_add,Int.natCast_mul,u,v,w,x,y,evalOne]

theorem linearSub (f g : Nat → Int) (r a b c d e : Int) :
    evalOne (fun i => f i - g i * r) a b c d e =
      evalOne f a b c d e - evalOne g a b c d e * r := by
  simp only [evalOne,Int.mul_sub, Int.add_mul,← Int.mul_assoc]
  omega

#print axioms evaluate
#print axioms linearSub
end Cube.S17.Adv
