import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-!
A factor of prescribed norm in ℤ[√(-2)] by a minimal lattice vector.
Everything is stated as identities and divisibilities between integers.
-/
namespace NormFactor

def form (x y : ℤ) : ℤ := x^2+2*y^2

private theorem nearest {n : ℤ} (hn : 0 < n) (z : ℤ) :
    ∃ r : ℤ, 4*(z-n*r)^2 ≤ n^2 := by
  let u := z + n/2
  have e := Int.emod_add_mul_ediv u n
  have lo := Int.emod_nonneg u hn.ne'
  have hi := Int.emod_lt_of_pos u hn
  refine ⟨u/n,?_⟩
  have a : 0 ≤ n-2*(z-n*(u/n)) := by unfold u at *; omega
  have b : 0 ≤ n+2*(z-n*(u/n)) := by unfold u at *; omega
  nlinarith only [mul_nonneg a b]

private theorem minimal {a : ℤ} (s : ℤ) (ha : 0 < a) :
    ∃ C D : ℤ, a ∣ C-s*D ∧ 0 < form C D ∧
    ∀ x y : ℤ, a ∣ x-s*y → 0 < form x y → form C D ≤ form x y := by
  classical
  let P := fun n : ℕ => ∃ C D : ℤ, a ∣ C-s*D ∧ 0 < form C D ∧ form C D = n
  have init : ∃ n, P n := by
    have v : 0 < form a 0 := by simpa [form] using sq_pos_of_pos ha
    exact ⟨(form a 0).toNat,a,0,by simp,v,by omega⟩
  obtain ⟨C,D,h,hp,he⟩ := Nat.find_spec init
  refine ⟨C,D,h,hp,?_⟩
  intro x y hx hy
  have : P (form x y).toNat := ⟨x,y,hx,hy,by omega⟩
  have := Nat.find_min' init this
  omega

private theorem divides {a s C D : ℤ} (hs : a ∣ s^2+2) (h : a ∣ C-s*D)
    (hp : 0 < form C D)
    (least : ∀ x y : ℤ, a ∣ x-s*y → 0 < form x y → form C D ≤ form x y)
    (X Y : ℤ) (hxy : a ∣ X-s*Y) :
    ∃ r w : ℤ, X=C*r-2*D*w ∧ Y=D*r+C*w := by
  obtain ⟨r,hr⟩ := nearest hp (X*C+2*Y*D)
  obtain ⟨w,hw⟩ := nearest hp (Y*C-X*D)
  let x := X-(C*r-2*D*w)
  let y := Y-(D*r+C*w)
  have lat : a ∣ x-s*y := by
    have aux : x-s*y=(X-s*Y)-(C-s*D)*r+((C-s*D)*s+(s^2+2)*D)*w := by
      unfold x y
      ring
    rw [aux]
    exact dvd_add (dvd_sub hxy (dvd_mul_of_dvd_left h _))
      (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hs _)) _)
  have iden : 4*form C D * form x y =
      4*(X*C+2*Y*D-form C D*r)^2 + 2*(4*(Y*C-X*D-form C D*w)^2) := by
    unfold x y form
    ring
  have zero : form x y ≤ 0 := by
    by_contra! hz
    have e := mul_le_mul_of_nonneg_left (least x y lat hz) hp.le
    nlinarith only [iden,hr,hw,e,sq_pos_of_pos hp]
  refine ⟨r,w,sub_eq_zero.mp ?_,sub_eq_zero.mp ?_⟩
  · change x = 0
    unfold form at zero
    nlinarith only [zero,sq_nonneg y,sq_nonneg x]
  · change y = 0
    unfold form at zero
    nlinarith only [zero,sq_nonneg y,sq_nonneg x]

/-- A root of -2 picks out a factor of a given odd norm. -/
theorem factor {a b A B s : ℤ} (ha : 0 < a) (hs : a ∣ s^2+2)
    (hAB : a ∣ A-s*B) (hq : A^2+2*B^2=a*b) :
    ∃ C D R S : ℤ, C^2+2*D^2=a ∧ R^2+2*S^2=b ∧
      A=C*R-2*D*S ∧ B=D*R+C*S ∧ a ∣ C-s*D := by
  obtain ⟨C,D,h,hp,hm⟩ := minimal s ha
  have all := divides hs h hp hm
  have low : a ∣ form C D := by
    rw [show form C D = (C-s*D)*(C+s*D)+(s^2+2)*D^2 by unfold form;ring]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hs _)
  obtain ⟨r,w,hr,hw⟩ := all a 0 (by simp)
  obtain ⟨j,k,_,hk⟩ := all s 1 (by simp)
  have ac : a*C=form C D*r := by
    unfold form
    linear_combination C*hr+2*D*hw
  have ad : a*D=form C D*(-w) := by
    unfold form
    linear_combination D*hr-C*hw
  have high : form C D ∣ a := by
    refine ⟨r*k-w*j,?_⟩
    linear_combination a*hk+k*ac+j*ad
  have hC : form C D = a := le_antisymm (Int.le_of_dvd ha high) (Int.le_of_dvd hp low)
  obtain ⟨R,S,e,f⟩ := all A B hAB
  refine ⟨C,D,R,S,hC,?_,e,f,h⟩
  apply mul_left_cancel₀ ha.ne'
  calc
    a*(R^2+2*S^2) = form C D * (R^2+2*S^2) := by rw [hC]
    _ = A^2+2*B^2 := by rw [e,f];unfold form;ring
    _ = a*b := hq

#print axioms factor
end NormFactor
