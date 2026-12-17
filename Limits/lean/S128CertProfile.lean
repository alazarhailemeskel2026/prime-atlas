import S128CertData
set_option autoImplicit false
set_option Elab.async false
namespace Cube.S17.Adv
open Cube.Optimal (allN poly)

def allowedN (a b c d e : Nat) : Bool :=
  let x := 330*b + 540*c + 645*d + 645*e
  let y := 126*c + 301*d + 1001*e
  let w := 330*b + 666*c + 946*d + 1146*e
  Nat.ble 4878 (715*a+715*b+595*c+420*d+210*e) &&
  Nat.ble 328 (35*d+455*e) &&
  Nat.ble 6308 x &&
  Nat.ble 2876 y &&
  Nat.ble 9311 (w + 75*((x-6308)/150)) &&
  Nat.ble 9311 (w + 75*((y-2876)/275)) &&
  Nat.ble (6308 + 36*d) (x + 108)

def extraN (i b c d e : Nat) : Nat :=
  let x := 330*b + 540*c + 645*d + 645*e - 6308
  let p := min (2*e) (min (x/150) ((x+345*e)/495))
  max (21 - 3*i) (max (12 - i) (max (i - 12 - p) (3*i - 51 - 3*p)))

def uVal (m : More) (a b c d e : Nat) : Nat :=
  a*m.u2 + b*m.u4 + c*m.u6 + d*m.u8 + e*m.u10

def passesN (a b c d e i : Nat) : Bool :=
  let h := 30 - i
  let r := 715*a + 715*b + 595*c + 420*d + 210*e - 4878
  let u := uVal (more i) a b c d e
  Nat.ble (2 * 17500 * 15488000 + 1 + 17 * 1024000000000 + 17 * (2*u*r) +
      3232000 * (68 * h * h + 27225))
    (17 * (poly (data i) a b c d e + 2 * (more i).j * extraN i b c d e) +
      3232000 * (2805 * h))

def checkN (a b c d e : Nat) : Bool :=
  let v := 3*a + 2*b + c + 8
  let i := v - e
  !allowedN a b c d e ||
    (Nat.ble e v && Nat.ble i 27 && passesN a b c d e i)

def checkAB (a b : Nat) : Bool :=
  allN (16-a-b) (fun c => allN (16-a-b-c) (fun d => checkN a b c d (16-a-b-c-d)))

private theorem allStep (f : Nat → Bool) (n : Nat)
    (h : f (n+1) = true) (prev : allN n f = true) : allN (n+1) f = true := by
  change (f (n+1) && allN n f) = true
  rw [h,prev]
  rfl

private theorem test_0_0 : checkAB 0 0 = true := by decide +kernel
private theorem test_0_1 : checkAB 0 1 = true := by decide +kernel
private theorem test_0_2 : checkAB 0 2 = true := by decide +kernel
private theorem test_0_3 : checkAB 0 3 = true := by decide +kernel
private theorem test_0_4 : checkAB 0 4 = true := by decide +kernel
private theorem test_0_5 : checkAB 0 5 = true := by decide +kernel
private theorem test_0_6 : checkAB 0 6 = true := by decide +kernel
private theorem test_0_7 : checkAB 0 7 = true := by decide +kernel
private theorem test_0_8 : checkAB 0 8 = true := by decide +kernel
private theorem test_0_9 : checkAB 0 9 = true := by decide +kernel
private theorem test_0_10 : checkAB 0 10 = true := by decide +kernel
private theorem test_0_11 : checkAB 0 11 = true := by decide +kernel
private theorem test_0_12 : checkAB 0 12 = true := by decide +kernel
private theorem test_0_13 : checkAB 0 13 = true := by decide +kernel
private theorem test_0_14 : checkAB 0 14 = true := by decide +kernel
private theorem test_0_15 : checkAB 0 15 = true := by decide +kernel
private theorem test_0_16 : checkAB 0 16 = true := by decide +kernel
private theorem row_0 : allN 16 (checkAB 0) = true :=
  allStep (checkAB 0) 15 test_0_16
    (allStep (checkAB 0) 14 test_0_15
    (allStep (checkAB 0) 13 test_0_14
    (allStep (checkAB 0) 12 test_0_13
    (allStep (checkAB 0) 11 test_0_12
    (allStep (checkAB 0) 10 test_0_11
    (allStep (checkAB 0) 9 test_0_10
    (allStep (checkAB 0) 8 test_0_9
    (allStep (checkAB 0) 7 test_0_8
    (allStep (checkAB 0) 6 test_0_7
    (allStep (checkAB 0) 5 test_0_6
    (allStep (checkAB 0) 4 test_0_5
    (allStep (checkAB 0) 3 test_0_4
    (allStep (checkAB 0) 2 test_0_3
    (allStep (checkAB 0) 1 test_0_2
    (allStep (checkAB 0) 0 test_0_1
    (test_0_0))))))))))))))))

private theorem test_1_0 : checkAB 1 0 = true := by decide +kernel
private theorem test_1_1 : checkAB 1 1 = true := by decide +kernel
private theorem test_1_2 : checkAB 1 2 = true := by decide +kernel
private theorem test_1_3 : checkAB 1 3 = true := by decide +kernel
private theorem test_1_4 : checkAB 1 4 = true := by decide +kernel
private theorem test_1_5 : checkAB 1 5 = true := by decide +kernel
private theorem test_1_6 : checkAB 1 6 = true := by decide +kernel
private theorem test_1_7 : checkAB 1 7 = true := by decide +kernel
private theorem test_1_8 : checkAB 1 8 = true := by decide +kernel
private theorem test_1_9 : checkAB 1 9 = true := by decide +kernel
private theorem test_1_10 : checkAB 1 10 = true := by decide +kernel
private theorem test_1_11 : checkAB 1 11 = true := by decide +kernel
private theorem test_1_12 : checkAB 1 12 = true := by decide +kernel
private theorem test_1_13 : checkAB 1 13 = true := by decide +kernel
private theorem test_1_14 : checkAB 1 14 = true := by decide +kernel
private theorem test_1_15 : checkAB 1 15 = true := by decide +kernel
private theorem row_1 : allN 15 (checkAB 1) = true :=
  allStep (checkAB 1) 14 test_1_15
    (allStep (checkAB 1) 13 test_1_14
    (allStep (checkAB 1) 12 test_1_13
    (allStep (checkAB 1) 11 test_1_12
    (allStep (checkAB 1) 10 test_1_11
    (allStep (checkAB 1) 9 test_1_10
    (allStep (checkAB 1) 8 test_1_9
    (allStep (checkAB 1) 7 test_1_8
    (allStep (checkAB 1) 6 test_1_7
    (allStep (checkAB 1) 5 test_1_6
    (allStep (checkAB 1) 4 test_1_5
    (allStep (checkAB 1) 3 test_1_4
    (allStep (checkAB 1) 2 test_1_3
    (allStep (checkAB 1) 1 test_1_2
    (allStep (checkAB 1) 0 test_1_1
    (test_1_0)))))))))))))))

private theorem test_2_0 : checkAB 2 0 = true := by decide +kernel
private theorem test_2_1 : checkAB 2 1 = true := by decide +kernel
private theorem test_2_2 : checkAB 2 2 = true := by decide +kernel
private theorem test_2_3 : checkAB 2 3 = true := by decide +kernel
private theorem test_2_4 : checkAB 2 4 = true := by decide +kernel
private theorem test_2_5 : checkAB 2 5 = true := by decide +kernel
private theorem test_2_6 : checkAB 2 6 = true := by decide +kernel
private theorem test_2_7 : checkAB 2 7 = true := by decide +kernel
private theorem test_2_8 : checkAB 2 8 = true := by decide +kernel
private theorem test_2_9 : checkAB 2 9 = true := by decide +kernel
private theorem test_2_10 : checkAB 2 10 = true := by decide +kernel
private theorem test_2_11 : checkAB 2 11 = true := by decide +kernel
private theorem test_2_12 : checkAB 2 12 = true := by decide +kernel
private theorem test_2_13 : checkAB 2 13 = true := by decide +kernel
private theorem test_2_14 : checkAB 2 14 = true := by decide +kernel
private theorem row_2 : allN 14 (checkAB 2) = true :=
  allStep (checkAB 2) 13 test_2_14
    (allStep (checkAB 2) 12 test_2_13
    (allStep (checkAB 2) 11 test_2_12
    (allStep (checkAB 2) 10 test_2_11
    (allStep (checkAB 2) 9 test_2_10
    (allStep (checkAB 2) 8 test_2_9
    (allStep (checkAB 2) 7 test_2_8
    (allStep (checkAB 2) 6 test_2_7
    (allStep (checkAB 2) 5 test_2_6
    (allStep (checkAB 2) 4 test_2_5
    (allStep (checkAB 2) 3 test_2_4
    (allStep (checkAB 2) 2 test_2_3
    (allStep (checkAB 2) 1 test_2_2
    (allStep (checkAB 2) 0 test_2_1
    (test_2_0))))))))))))))

private theorem test_3_0 : checkAB 3 0 = true := by decide +kernel
private theorem test_3_1 : checkAB 3 1 = true := by decide +kernel
private theorem test_3_2 : checkAB 3 2 = true := by decide +kernel
private theorem test_3_3 : checkAB 3 3 = true := by decide +kernel
private theorem test_3_4 : checkAB 3 4 = true := by decide +kernel
private theorem test_3_5 : checkAB 3 5 = true := by decide +kernel
private theorem test_3_6 : checkAB 3 6 = true := by decide +kernel
private theorem test_3_7 : checkAB 3 7 = true := by decide +kernel
private theorem test_3_8 : checkAB 3 8 = true := by decide +kernel
private theorem test_3_9 : checkAB 3 9 = true := by decide +kernel
private theorem test_3_10 : checkAB 3 10 = true := by decide +kernel
private theorem test_3_11 : checkAB 3 11 = true := by decide +kernel
private theorem test_3_12 : checkAB 3 12 = true := by decide +kernel
private theorem test_3_13 : checkAB 3 13 = true := by decide +kernel
private theorem row_3 : allN 13 (checkAB 3) = true :=
  allStep (checkAB 3) 12 test_3_13
    (allStep (checkAB 3) 11 test_3_12
    (allStep (checkAB 3) 10 test_3_11
    (allStep (checkAB 3) 9 test_3_10
    (allStep (checkAB 3) 8 test_3_9
    (allStep (checkAB 3) 7 test_3_8
    (allStep (checkAB 3) 6 test_3_7
    (allStep (checkAB 3) 5 test_3_6
    (allStep (checkAB 3) 4 test_3_5
    (allStep (checkAB 3) 3 test_3_4
    (allStep (checkAB 3) 2 test_3_3
    (allStep (checkAB 3) 1 test_3_2
    (allStep (checkAB 3) 0 test_3_1
    (test_3_0)))))))))))))

private theorem test_4_0 : checkAB 4 0 = true := by decide +kernel
private theorem test_4_1 : checkAB 4 1 = true := by decide +kernel
private theorem test_4_2 : checkAB 4 2 = true := by decide +kernel
private theorem test_4_3 : checkAB 4 3 = true := by decide +kernel
private theorem test_4_4 : checkAB 4 4 = true := by decide +kernel
private theorem test_4_5 : checkAB 4 5 = true := by decide +kernel
private theorem test_4_6 : checkAB 4 6 = true := by decide +kernel
private theorem test_4_7 : checkAB 4 7 = true := by decide +kernel
private theorem test_4_8 : checkAB 4 8 = true := by decide +kernel
private theorem test_4_9 : checkAB 4 9 = true := by decide +kernel
private theorem test_4_10 : checkAB 4 10 = true := by decide +kernel
private theorem test_4_11 : checkAB 4 11 = true := by decide +kernel
private theorem test_4_12 : checkAB 4 12 = true := by decide +kernel
private theorem row_4 : allN 12 (checkAB 4) = true :=
  allStep (checkAB 4) 11 test_4_12
    (allStep (checkAB 4) 10 test_4_11
    (allStep (checkAB 4) 9 test_4_10
    (allStep (checkAB 4) 8 test_4_9
    (allStep (checkAB 4) 7 test_4_8
    (allStep (checkAB 4) 6 test_4_7
    (allStep (checkAB 4) 5 test_4_6
    (allStep (checkAB 4) 4 test_4_5
    (allStep (checkAB 4) 3 test_4_4
    (allStep (checkAB 4) 2 test_4_3
    (allStep (checkAB 4) 1 test_4_2
    (allStep (checkAB 4) 0 test_4_1
    (test_4_0))))))))))))

private theorem test_5_0 : checkAB 5 0 = true := by decide +kernel
private theorem test_5_1 : checkAB 5 1 = true := by decide +kernel
private theorem test_5_2 : checkAB 5 2 = true := by decide +kernel
private theorem test_5_3 : checkAB 5 3 = true := by decide +kernel
private theorem test_5_4 : checkAB 5 4 = true := by decide +kernel
private theorem test_5_5 : checkAB 5 5 = true := by decide +kernel
private theorem test_5_6 : checkAB 5 6 = true := by decide +kernel
private theorem test_5_7 : checkAB 5 7 = true := by decide +kernel
private theorem test_5_8 : checkAB 5 8 = true := by decide +kernel
private theorem test_5_9 : checkAB 5 9 = true := by decide +kernel
private theorem test_5_10 : checkAB 5 10 = true := by decide +kernel
private theorem test_5_11 : checkAB 5 11 = true := by decide +kernel
private theorem row_5 : allN 11 (checkAB 5) = true :=
  allStep (checkAB 5) 10 test_5_11
    (allStep (checkAB 5) 9 test_5_10
    (allStep (checkAB 5) 8 test_5_9
    (allStep (checkAB 5) 7 test_5_8
    (allStep (checkAB 5) 6 test_5_7
    (allStep (checkAB 5) 5 test_5_6
    (allStep (checkAB 5) 4 test_5_5
    (allStep (checkAB 5) 3 test_5_4
    (allStep (checkAB 5) 2 test_5_3
    (allStep (checkAB 5) 1 test_5_2
    (allStep (checkAB 5) 0 test_5_1
    (test_5_0)))))))))))

private theorem test_6_0 : checkAB 6 0 = true := by decide +kernel
private theorem test_6_1 : checkAB 6 1 = true := by decide +kernel
private theorem test_6_2 : checkAB 6 2 = true := by decide +kernel
private theorem test_6_3 : checkAB 6 3 = true := by decide +kernel
private theorem test_6_4 : checkAB 6 4 = true := by decide +kernel
private theorem test_6_5 : checkAB 6 5 = true := by decide +kernel
private theorem test_6_6 : checkAB 6 6 = true := by decide +kernel
private theorem test_6_7 : checkAB 6 7 = true := by decide +kernel
private theorem test_6_8 : checkAB 6 8 = true := by decide +kernel
private theorem test_6_9 : checkAB 6 9 = true := by decide +kernel
private theorem test_6_10 : checkAB 6 10 = true := by decide +kernel
private theorem row_6 : allN 10 (checkAB 6) = true :=
  allStep (checkAB 6) 9 test_6_10
    (allStep (checkAB 6) 8 test_6_9
    (allStep (checkAB 6) 7 test_6_8
    (allStep (checkAB 6) 6 test_6_7
    (allStep (checkAB 6) 5 test_6_6
    (allStep (checkAB 6) 4 test_6_5
    (allStep (checkAB 6) 3 test_6_4
    (allStep (checkAB 6) 2 test_6_3
    (allStep (checkAB 6) 1 test_6_2
    (allStep (checkAB 6) 0 test_6_1
    (test_6_0))))))))))

private theorem test_7_0 : checkAB 7 0 = true := by decide +kernel
private theorem test_7_1 : checkAB 7 1 = true := by decide +kernel
private theorem test_7_2 : checkAB 7 2 = true := by decide +kernel
private theorem test_7_3 : checkAB 7 3 = true := by decide +kernel
private theorem test_7_4 : checkAB 7 4 = true := by decide +kernel
private theorem test_7_5 : checkAB 7 5 = true := by decide +kernel
private theorem test_7_6 : checkAB 7 6 = true := by decide +kernel
private theorem test_7_7 : checkAB 7 7 = true := by decide +kernel
private theorem test_7_8 : checkAB 7 8 = true := by decide +kernel
private theorem test_7_9 : checkAB 7 9 = true := by decide +kernel
private theorem row_7 : allN 9 (checkAB 7) = true :=
  allStep (checkAB 7) 8 test_7_9
    (allStep (checkAB 7) 7 test_7_8
    (allStep (checkAB 7) 6 test_7_7
    (allStep (checkAB 7) 5 test_7_6
    (allStep (checkAB 7) 4 test_7_5
    (allStep (checkAB 7) 3 test_7_4
    (allStep (checkAB 7) 2 test_7_3
    (allStep (checkAB 7) 1 test_7_2
    (allStep (checkAB 7) 0 test_7_1
    (test_7_0)))))))))

private theorem test_8_0 : checkAB 8 0 = true := by decide +kernel
private theorem test_8_1 : checkAB 8 1 = true := by decide +kernel
private theorem test_8_2 : checkAB 8 2 = true := by decide +kernel
private theorem test_8_3 : checkAB 8 3 = true := by decide +kernel
private theorem test_8_4 : checkAB 8 4 = true := by decide +kernel
private theorem test_8_5 : checkAB 8 5 = true := by decide +kernel
private theorem test_8_6 : checkAB 8 6 = true := by decide +kernel
private theorem test_8_7 : checkAB 8 7 = true := by decide +kernel
private theorem test_8_8 : checkAB 8 8 = true := by decide +kernel
private theorem row_8 : allN 8 (checkAB 8) = true :=
  allStep (checkAB 8) 7 test_8_8
    (allStep (checkAB 8) 6 test_8_7
    (allStep (checkAB 8) 5 test_8_6
    (allStep (checkAB 8) 4 test_8_5
    (allStep (checkAB 8) 3 test_8_4
    (allStep (checkAB 8) 2 test_8_3
    (allStep (checkAB 8) 1 test_8_2
    (allStep (checkAB 8) 0 test_8_1
    (test_8_0))))))))

private theorem test_9_0 : checkAB 9 0 = true := by decide +kernel
private theorem test_9_1 : checkAB 9 1 = true := by decide +kernel
private theorem test_9_2 : checkAB 9 2 = true := by decide +kernel
private theorem test_9_3 : checkAB 9 3 = true := by decide +kernel
private theorem test_9_4 : checkAB 9 4 = true := by decide +kernel
private theorem test_9_5 : checkAB 9 5 = true := by decide +kernel
private theorem test_9_6 : checkAB 9 6 = true := by decide +kernel
private theorem test_9_7 : checkAB 9 7 = true := by decide +kernel
private theorem row_9 : allN 7 (checkAB 9) = true :=
  allStep (checkAB 9) 6 test_9_7
    (allStep (checkAB 9) 5 test_9_6
    (allStep (checkAB 9) 4 test_9_5
    (allStep (checkAB 9) 3 test_9_4
    (allStep (checkAB 9) 2 test_9_3
    (allStep (checkAB 9) 1 test_9_2
    (allStep (checkAB 9) 0 test_9_1
    (test_9_0)))))))

private theorem test_10_0 : checkAB 10 0 = true := by decide +kernel
private theorem test_10_1 : checkAB 10 1 = true := by decide +kernel
private theorem test_10_2 : checkAB 10 2 = true := by decide +kernel
private theorem test_10_3 : checkAB 10 3 = true := by decide +kernel
private theorem test_10_4 : checkAB 10 4 = true := by decide +kernel
private theorem test_10_5 : checkAB 10 5 = true := by decide +kernel
private theorem test_10_6 : checkAB 10 6 = true := by decide +kernel
private theorem row_10 : allN 6 (checkAB 10) = true :=
  allStep (checkAB 10) 5 test_10_6
    (allStep (checkAB 10) 4 test_10_5
    (allStep (checkAB 10) 3 test_10_4
    (allStep (checkAB 10) 2 test_10_3
    (allStep (checkAB 10) 1 test_10_2
    (allStep (checkAB 10) 0 test_10_1
    (test_10_0))))))

private theorem test_11_0 : checkAB 11 0 = true := by decide +kernel
private theorem test_11_1 : checkAB 11 1 = true := by decide +kernel
private theorem test_11_2 : checkAB 11 2 = true := by decide +kernel
private theorem test_11_3 : checkAB 11 3 = true := by decide +kernel
private theorem test_11_4 : checkAB 11 4 = true := by decide +kernel
private theorem test_11_5 : checkAB 11 5 = true := by decide +kernel
private theorem row_11 : allN 5 (checkAB 11) = true :=
  allStep (checkAB 11) 4 test_11_5
    (allStep (checkAB 11) 3 test_11_4
    (allStep (checkAB 11) 2 test_11_3
    (allStep (checkAB 11) 1 test_11_2
    (allStep (checkAB 11) 0 test_11_1
    (test_11_0)))))

private theorem test_12_0 : checkAB 12 0 = true := by decide +kernel
private theorem test_12_1 : checkAB 12 1 = true := by decide +kernel
private theorem test_12_2 : checkAB 12 2 = true := by decide +kernel
private theorem test_12_3 : checkAB 12 3 = true := by decide +kernel
private theorem test_12_4 : checkAB 12 4 = true := by decide +kernel
private theorem row_12 : allN 4 (checkAB 12) = true :=
  allStep (checkAB 12) 3 test_12_4
    (allStep (checkAB 12) 2 test_12_3
    (allStep (checkAB 12) 1 test_12_2
    (allStep (checkAB 12) 0 test_12_1
    (test_12_0))))

private theorem test_13_0 : checkAB 13 0 = true := by decide +kernel
private theorem test_13_1 : checkAB 13 1 = true := by decide +kernel
private theorem test_13_2 : checkAB 13 2 = true := by decide +kernel
private theorem test_13_3 : checkAB 13 3 = true := by decide +kernel
private theorem row_13 : allN 3 (checkAB 13) = true :=
  allStep (checkAB 13) 2 test_13_3
    (allStep (checkAB 13) 1 test_13_2
    (allStep (checkAB 13) 0 test_13_1
    (test_13_0)))

private theorem test_14_0 : checkAB 14 0 = true := by decide +kernel
private theorem test_14_1 : checkAB 14 1 = true := by decide +kernel
private theorem test_14_2 : checkAB 14 2 = true := by decide +kernel
private theorem row_14 : allN 2 (checkAB 14) = true :=
  allStep (checkAB 14) 1 test_14_2
    (allStep (checkAB 14) 0 test_14_1
    (test_14_0))

private theorem test_15_0 : checkAB 15 0 = true := by decide +kernel
private theorem test_15_1 : checkAB 15 1 = true := by decide +kernel
private theorem row_15 : allN 1 (checkAB 15) = true :=
  allStep (checkAB 15) 0 test_15_1
    (test_15_0)

private theorem test_16_0 : checkAB 16 0 = true := by decide +kernel
private theorem row_16 : allN 0 (checkAB 16) = true :=
  test_16_0

theorem checkedRows : allN 16 (fun a => allN (16-a) (checkAB a)) = true :=
  allStep (fun a => allN (16-a) (checkAB a)) 15 row_16
    (allStep (fun a => allN (16-a) (checkAB a)) 14 row_15
    (allStep (fun a => allN (16-a) (checkAB a)) 13 row_14
    (allStep (fun a => allN (16-a) (checkAB a)) 12 row_13
    (allStep (fun a => allN (16-a) (checkAB a)) 11 row_12
    (allStep (fun a => allN (16-a) (checkAB a)) 10 row_11
    (allStep (fun a => allN (16-a) (checkAB a)) 9 row_10
    (allStep (fun a => allN (16-a) (checkAB a)) 8 row_9
    (allStep (fun a => allN (16-a) (checkAB a)) 7 row_8
    (allStep (fun a => allN (16-a) (checkAB a)) 6 row_7
    (allStep (fun a => allN (16-a) (checkAB a)) 5 row_6
    (allStep (fun a => allN (16-a) (checkAB a)) 4 row_5
    (allStep (fun a => allN (16-a) (checkAB a)) 3 row_4
    (allStep (fun a => allN (16-a) (checkAB a)) 2 row_3
    (allStep (fun a => allN (16-a) (checkAB a)) 1 row_2
    (allStep (fun a => allN (16-a) (checkAB a)) 0 row_1
    (row_0))))))))))))))))

#print axioms checkedRows
end Cube.S17.Adv

