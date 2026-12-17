import S128CertTables
import S128CertPoly
set_option autoImplicit false
set_option Elab.async false
namespace Cube.S17.Adv
open Cube.Optimal (allN allN_ok poly)

private theorem natMin (a b : Nat) : (min a b : Nat) = min (a:Int) (b:Int) := by omega

private theorem merge (a b c : Nat) :
    ((max (a-b) c : Nat) : Int) = max ((a:Int)-b) (c:Int) := by omega

private theorem tail (a b c d : Nat) :
    ((max (a-b) (c-d) : Nat) : Int) =
      max 0 (max ((a:Int)-b) ((c:Int)-d)) := by omega

private theorem pull (x y z : Int) : max (x-z) (y-z) = max x y - z := by omega

private theorem extraInt (i p : Nat) (z : Int) (hz : (i:Int)-8 = z) :
    ((max (21 - 3*i) (max (12 - i) (max (i - 12 - p) (3*i - 51 - 3*p))) : Nat) : Int) =
    max (-3 - 2*z) (max 4 (max z (max (2*z - 4 - p) (4*z - 27 - 3*p)))) - z := by
  rw [merge,merge,Nat.sub_sub,Nat.sub_sub,tail]
  rw [show ((21:Nat):Int) - ↑(3*i) = (-3-2*z)-z by omega,
      show ((12:Nat):Int) - ↑i = 4-z by omega,
      show (i:Int) - ↑(12+p) = (2*z-4-p)-z by omega,
      show ((3*i:Nat):Int) - ↑(51+3*p) = (4*z-27-3*p)-z by omega,
      pull, show (0:Int) = z-z by omega,pull,pull,pull]

private theorem extra (i b c d e : Nat) (z : Int) (hz : (i:Int)-8 = z)
    (pos : 6308 ≤ 330*(b:Int) + 540*c + 645*d + 645*e) :
    (extraN i b c d e : Int) = energy z b c d e - z := by
  let x := 330*b+540*c+645*d+645*e-6308
  let p := min (2*e) (min (x/150) ((x+345*e)/495))
  have ok : 6308 ≤ 330*b+540*c+645*d+645*e := by omega
  have ex : (x:Int) = slack8 b c d e := by
    unfold x
    rw [Int.natCast_sub ok]
    simp only [Int.natCast_add,Int.natCast_mul]
    rfl
  have ep : (p:Int) = boundExtra b c d e := by
    simp only [p,natMin,Int.natCast_ediv,Int.natCast_add,Int.natCast_mul,ex]
    rfl
  have h := extraInt i p z hz
  rw [ep] at h
  exact h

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
  obtain ⟨p1,p2,p3,p4,p5,p6,p7⟩ := had
  have h3 : 6308 ≤ 330*b+540*c+645*d+645*e := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add]
    exact p3
  have h4 : 2876 ≤ 126*c+301*d+1001*e := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add]
    exact p4
  simp only [allowedN, Bool.and_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,h3⟩,h4⟩,?_⟩,?_⟩,?_⟩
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

  · omega

private theorem margin (x y w u r j p : Int)
    (h : 2 * 17500 * 15488000 + 1 + 17 * 1024000000000 + 17 * (2*u*r) +
      3232000 * (68 * y * y + 27225) ≤
      17 * (2*x+w+1024000000000 + 2*j*p) + 3232000 * (2805*y)) :
    2 * 17500 * 15488000 < 17*(2*(x-u*r)+w+2*j*p) -
      3232000*(68*y*y - 2805*y + 27225) := by
  rw [Int.mul_assoc 2 u r] at h
  omega

private theorem natRow (a b c d e : Nat) (z : Int) (total : a+b+c+d+e=16)
    (hz : z = 3*(a:Int) + 2*b + c - e) (had : admitted a b c d e) :
    -8 ≤ z ∧ z ≤ 19 ∧ 2 * 17500 * 15488000 < scoreRow z (coeffA z) (coeffU z) (coeffW z) (coeffJ z) a b c d e := by
  have test := finished a b c d e total
  simp only [checkN,allowed a b c d e had,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Nat.ble_eq] at test
  let i := 3*a + 2*b + c + 8 - e
  obtain ⟨⟨lv,hi⟩,eval⟩ := test
  have ii : i < 28 := by unfold i;omega
  have zi : (i:Int) - 8 = z := by unfold i; omega
  have hh : ((30 - i : Nat):Int) = 22-z := by omega
  have counts : (a:Int)+b+c+d+e=16 := by omega
  obtain ⟨ev,eu,ej⟩ := evaluate i a b c d e z ii zi counts
  have ep := extra i b c d e z zi had.2.2.1
  have h6 : 4878 ≤ 715*a + 715*b + 595*c + 420*d + 210*e := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul]
    exact had.1
  have hR : ((715*a + 715*b + 595*c + 420*d + 210*e - 4878 : Nat) : Int) = R6 a b c d e := by
    rw [Int.natCast_sub h6]
    simp only [Int.natCast_add,Int.natCast_mul]
    rfl
  refine ⟨by omega, by omega, ?_⟩
  change passesN a b c d e i = true at eval
  unfold passesN at eval
  simp only [Nat.ble_eq] at eval
  have cv := Int.ofNat_le.mpr eval
  simp only [Int.natCast_add,Int.natCast_mul,hh,ev,eu,ej,ep,hR] at cv
  unfold scoreRow
  rw [linearSub (fun r => coeffA z r - q r * K z r) (coeffU z) (R6 a b c d e)]
  exact margin _ _ _ _ _ _ _ cv

theorem rowCheck (a b c d e z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (total : a+b+c+d+e = 16) (hz : z = 3*a + 2*b + c - e) (had : admitted a b c d e) :
    -8 ≤ z ∧ z ≤ 19 ∧ 2 * 17500 * 15488000 < scoreRow z (coeffA z) (coeffU z) (coeffW z) (coeffJ z) a b c d e := by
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
end Cube.S17.Adv
