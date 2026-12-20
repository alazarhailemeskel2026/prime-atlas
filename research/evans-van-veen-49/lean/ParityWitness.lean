import Universal49
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

theorem choose_y {a b : ℤ} (odd : (a*b)%2=1) (co : IsCoprime a b)
    (s e : ℤ) : ∃ y : ℤ, y≠0 ∧ b ∣ y ∧ a ∣ y-s ∧ y%2=e%2 := by
  obtain ⟨i,j,eq⟩ := co
  let z := j*b*s
  let y := z+a*b*(e-z)
  have by' : b ∣ y := ⟨j*s+a*(e-z),by unfold y z;ring⟩
  have ay : a ∣ y-s := ⟨b*(e-z)-i*s,by unfold y z;linear_combination s*eq⟩
  have par : y%2=e%2 := by
    have h := Int.mul_emod (a*b) (e-z) 2
    rw [odd,one_mul] at h
    unfold y
    omega
  by_cases hy : y=0
  · rw [hy] at par ay
    exact ⟨2*(a*b),by omega,⟨2*a,by ring⟩,
      by rw [show 2*(a*b)-s=2*(a*b)+(0-s) by ring]
         exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) ay,by omega⟩
  exact ⟨y,hy,by',ay,par⟩

theorem two_norms {a b C D x y k : ℤ} (ap : 0<a) (h : a=C^2+2*D^2)
    (ax : k*y^2-1=a*x) (kh : 2*k=a*b-1)
    (ys : a ∣ y^2+2) (cs : a ∣ C-y*D) :
    ∃ E F : ℤ, IsCoprime E F ∧ a*x^2+2*b*y^2=E^2+2*F^2 := by
  let H := a*x+2
  have dv : a ∣ C*H-2*D*y := by
    rw [show C*H-2*D*y=a*(x*C)+2*(C-y*D) by unfold H;ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right cs _)
  have dw : a ∣ D*H+C*y := by
    rw [show D*H+C*y=a*(x*D)+(C-y*D)*y+(y^2+2)*D by unfold H;ring]
    exact dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left cs _)) (dvd_mul_of_dvd_left ys _)
  obtain ⟨E,e⟩ := dv
  obtain ⟨F,f⟩ := dw
  have p : C*E+2*D*F=H := by
    apply mul_left_cancel₀ ap.ne'
    linear_combination -C*e-2*D*f-H*h
  have r : C*F-D*E=y := by
    apply mul_left_cancel₀ ap.ne'
    linear_combination D*e-C*f-y*h
  have prim : IsCoprime E F := by
    refine ⟨C+k*y*D,2*D-k*y*C,?_⟩
    unfold H at p
    linear_combination p-k*y*r-ax
  refine ⟨E,F,prim,?_⟩
  apply mul_left_cancel₀ ap.ne'
  calc
    a*(a*x^2+2*b*y^2)=H^2+2*y^2 := by
      unfold H
      linear_combination 4*ax-2*y^2*kh
    _ = (C*E+2*D*F)^2+2*(C*F-D*E)^2 := by rw [p,r]
    _ = a*(E^2+2*F^2) := by rw [h];ring

theorem parity_construction {a b C D s : ℤ} (ap : 0<a) (bp : 0<b) (ao : a%2=1)
    (ho : (a*b)%8=1) (co : IsCoprime a b)
    (cd : a=C^2+2*D^2) (hs : a ∣ s^2+2) (ds : a ∣ C-s*D) (e : ℤ) :
    ∃ u x y E F : ℤ, valid a b u x y E F ∧ y%2=e%2 := by
  obtain ⟨y,nz,by',ay,par⟩ := choose_y (a:=a) (b:=b) (by omega) co s e
  have cs : a ∣ C-y*D := by
    rw [show C-y*D=C-s*D-(y-s)*D by ring]
    exact dvd_sub ds (dvd_mul_of_dvd_left ay _)
  have ys : a ∣ y^2+2 := by
    rw [show y^2+2=s^2+2+(y-s)*(y+s) by ring]
    exact dvd_add hs (dvd_mul_of_dvd_left ay _)
  let k := (a*b-1)/2
  have kh : 2*k=a*b-1 := by unfold k;omega
  have even : k%2=0 := by omega
  have h : a ∣ k*y^2-1 := by
    apply (coprime_two ao).dvd_of_dvd_mul_left
    obtain ⟨l,h⟩ := ys
    exact ⟨b*y^2-l,by linear_combination y^2*kh-h⟩
  obtain ⟨x,ax⟩ := h
  obtain ⟨E,F,ef,eu⟩ := two_norms ap cd ax kh ys cs
  let u := a*x^2+2*b*y^2
  have cop : IsCoprime (a*x) y := ⟨-1,k*y,by linear_combination ax⟩
  have xc : IsCoprime b x := (cop.of_mul_left_right.symm.of_isCoprime_of_dvd_left by')
  have cp : IsCoprime (a*b) u := by
    have au : IsCoprime a u := by
      unfold u
      rw [add_comm,mul_comm a]
      exact (((coprime_two ao).mul_right co).mul_right cop.of_mul_left_left.pow_right).add_mul_right_right _
    have bu : IsCoprime b u := by
      unfold u
      rw [show 2*b*y^2=2*y^2*b by ring]
      exact (co.symm.mul_right xc.pow_right).add_mul_right_right _
    exact au.mul_left bu
  have xo : x%2=1 := by
    have j := Int.mul_emod a x 2
    have l := Int.mul_emod k (y^2) 2
    rw [even,zero_mul] at l
    rw [ao,one_mul] at j
    omega
  have uo : u%2=1 := by
    have xa : x^2%2=1 := by have := sq8 x;omega
    unfold u
    rw [show a*x^2+2*b*y^2=a*x^2+2*(b*y^2) by ring]
    have q := Int.mul_emod a (x^2) 2
    rw [ao,xa] at q
    omega
  have up : 1<u := by
    have ny := mul_pos bp (sq_pos_of_ne_zero nz)
    have nx := mul_nonneg ap.le (sq_nonneg x)
    unfold u
    nlinarith only [ny,nx]
  exact ⟨u,x,y,E,F,⟨up,uo,cp,cop.of_mul_left_right,ef,rfl,eu⟩,par⟩

/-- On the very same diagonal form inputs exist for each parity of y,
including for non-squarefree primitive norms. -/
theorem parity_input {a b : ℕ} {A B : ℤ} (ho : (a*b)%8=1)
    (co : IsCoprime (a:ℤ) (b:ℤ)) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) (e : ℤ) :
    ∃ (u : ℕ) (x y E F z : ℤ), input a (2*b) (a*b) u x y E F z ∧ y%2=e%2 := by
  obtain ⟨ha,hb⟩ := odds ho
  obtain ⟨s,hs,hsq⟩ := roots ab eq
  have d : (a:ℤ) ∣ (a:ℤ)*b := dvd_mul_right _ _
  obtain ⟨C,D,R,S,hu,_,_,_,hc⟩ :=
    factor (a:=(a:ℤ)) (by omega) (dvd_trans d hsq) (dvd_trans d hs) eq
  have jo : ((a:ℤ)*b)%8=1 := by rw [← Nat.cast_mul];omega
  obtain ⟨w,x,y,E,F,hw,py⟩ := parity_construction (by omega) (by omega) (by omega) jo
    co hu.symm (dvd_trans d hsq) hc e
  let u := w.toNat
  have uw : (u:ℤ)=w := by have h := hw.1;unfold u;omega
  have good : valid a b u x y E F := by rw [uw];exact hw
  have mem := membership ho good
  obtain ⟨_,_,_,xy,ef,ax,eu⟩ := good
  obtain ⟨z,hz,hz2⟩ := roots ef eu.symm
  refine ⟨u,x,y,E,F,z,⟨mem,xy,?_,ef,eu,y_coprime ef eu.symm,hz,hz2⟩,py⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact ax

#print axioms parity_input
end NormFactor
