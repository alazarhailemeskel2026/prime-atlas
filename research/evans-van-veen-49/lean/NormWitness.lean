import Diagonal
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

/-- An integer represented primitively by the diagonal form and the norm form. -/
def valid (a b u x y E F : ℤ) : Prop :=
  1<u ∧ u%2=1 ∧ IsCoprime (a*b) u ∧ IsCoprime x y ∧ IsCoprime E F ∧
  u=a*x^2+2*b*y^2 ∧ u=E^2+2*F^2

theorem primary (b s : ℤ) (hb : 0<b) :
    ∃ u x y E F : ℤ, valid 1 b u x y E F ∧ b ∣ (E+F*s)-1 := by
  let x := 2*b-1-2*b^2
  let E := x+2
  let F := 2*b
  let u := x^2+8*b
  have hx : x%2=1 := by unfold x;omega
  have oddx : x^2%2=1 := by have := sq8 x;omega
  have ab : IsCoprime b x := by refine ⟨2-2*b,-1,?_⟩;unfold x;ring
  have eu : IsCoprime E F := by refine ⟨1,b-1,?_⟩;unfold E F x;ring
  have n : u=E^2+2*F^2 := by unfold u E F x;ring
  refine ⟨u,x,2,E,F,⟨?_,?_,?_,coprime_two hx,eu,?_,n⟩,?_⟩
  · unfold u
    nlinarith [sq_nonneg x]
  · unfold u
    omega
  · rw [one_mul]
    exact ab.pow_right.add_mul_right_right 8
  · unfold u
    ring
  · exact ⟨2-2*b+2*s,by unfold E F x;ring⟩

theorem secondary {a b C D s : ℤ} (ha : 1<a) (hb : 0<b) (ho : a%2=1)
    (co : IsCoprime a b) (cd : IsCoprime C D)
    (hn : a=C^2+2*D^2) (hs : a ∣ C-s*D) :
    ∃ u x y E F : ℤ, valid a b u x y E F ∧ a*b ∣ (E+F*s)-(C+D*s) := by
  let v := C*D
  let w := b*v^2
  let x := 2*w-1
  let y := 2*C*v
  let E := C*(1+2*w)
  let F := D*(1-2*w)
  let u := a*x^2+2*b*y^2
  have co2 := coprime_two ho
  have codd : C%2=1 := by have := sq8 C;omega
  have dc := (y_coprime cd hn.symm).symm
  have cc : IsCoprime C a := by
    rw [hn,add_comm,show C^2=C*C by ring]
    exact ((coprime_two codd).mul_right cd.pow_right).add_mul_right_right _
  have yc : IsCoprime a y := (co2.mul_right cc.symm).mul_right (cc.symm.mul_right dc)
  have xc : IsCoprime b x := by refine ⟨2*v^2,-1,?_⟩;unfold x w;ring
  have hc : IsCoprime (a*b) u := by
    have hu : IsCoprime a u := by
      unfold u
      rw [add_comm,mul_comm a]
      exact ((co2.mul_right co).mul_right yc.pow_right).add_mul_right_right _
    have hv : IsCoprime b u := by
      unfold u
      rw [show 2*b*y^2=2*y^2*b by ring]
      exact (co.symm.mul_right xc.pow_right).add_mul_right_right _
    exact hu.mul_left hv
  have xy : IsCoprime x y := by
    exact ⟨-1,b*D,by unfold x y w v;ring⟩
  have ef : IsCoprime E F := by
    have l : IsCoprime C (1-2*w) := by
      exact ⟨2*b*C*D^2,1,by unfold w v;ring⟩
    have r : IsCoprime (1+2*w) D := by
      exact ⟨1,-2*b*C^2*D,by unfold w v;ring⟩
    have lr : IsCoprime (1+2*w) (1-2*w) := by
      exact ⟨1-w,-w,by ring⟩
    exact (cd.mul_right l).mul_left (r.mul_right lr)
  have xo : x%2=1 := by unfold x;omega
  have positive : 1<u := by
    have nx : 1 ≤ x^2 := by have := sq_pos_of_ne_zero (show x≠0 by omega);omega
    have nx' := mul_le_mul_of_nonneg_left nx (show 0≤a by omega)
    have ny := mul_nonneg (show 0≤2*b by omega) (sq_nonneg y)
    unfold u
    nlinarith only [ha,nx',ny]
  have uo : u%2=1 := by
    have xa : x^2%2=1 := by have := sq8 x; omega
    unfold u
    rw [show a*x^2+2*b*y^2=a*x^2+2*(b*y^2) by ring]
    have q := Int.mul_emod a (x^2) 2
    rw [ho,xa] at q
    omega
  refine ⟨u,x,y,E,F,⟨positive,uo,hc,xy,ef,rfl,?_⟩,?_⟩
  · unfold u E F x y w
    rw [hn]
    ring
  · obtain ⟨z,hz⟩ := hs
    refine ⟨2*v^2*z,?_⟩
    unfold E F w
    linear_combination 2*b*v^2*hz

#print axioms primary
#print axioms secondary
end NormFactor
