import Sharp49
set_option autoImplicit false
open scoped NumberTheorySymbols
namespace NormFactor
namespace Forms49

/-!
A proper class is a quotient by actual integer substitutions of determinant
one. Its elements may be represented by integral binary forms of any shape.
Only classes admitting a positive diagonal representative of discriminant
-8q are used below. The group law on classes is not needed.
-/
abbrev Form := ℤ → ℤ → ℤ

def proper (f g : Form) : Prop :=
  ∃ r s t u : ℤ, r*u-s*t=1 ∧ ∀ x y : ℤ, f (r*x+s*y) (t*x+u*y) = g x y

theorem refl (f : Form) : proper f f :=
  ⟨1,0,0,1,by decide,by intros; simp⟩

theorem symm {f g : Form} (h : proper f g) : proper g f := by
  obtain ⟨r,s,t,u,d,e⟩ := h
  refine ⟨u,-s,-t,r,by linear_combination d,?_⟩
  intro x y
  rw [← e]
  congr 1
  · linear_combination x*d
  · linear_combination y*d

theorem trans {f g k : Form} (h : proper f g) (h' : proper g k) : proper f k := by
  obtain ⟨r,s,t,u,d,e⟩ := h
  obtain ⟨v,w,m,n,d',e'⟩ := h'
  refine ⟨r*v+s*m,r*w+s*n,t*v+u*m,t*w+u*n,?_,?_⟩
  · linear_combination (v*n-w*m)*d+d'
  · intro x y
    rw [← e',← e]
    congr 1 <;> ring

def rel : Setoid Form where
  r := proper
  iseqv := ⟨refl,fun h => symm h,fun h k => trans h k⟩

abbrev Class := Quotient rel

def ofForm (f : Form) : Class := Quotient.mk rel f
def diag (a c : ℕ) : Form := fun x y => a*x^2+c*y^2

theorem swap (a c : ℕ) : ofForm (diag a c)=ofForm (diag c a) := by
  apply Quotient.sound
  change proper _ _
  exact ⟨0,-1,1,0,by decide,by intros; unfold diag; ring⟩

/-- Allow a witness on any representative of the proper class. -/
def represents (C : Class) (n : ℕ) : Prop :=
  ∃ (g : Form) (x y : ℤ), ofForm g=C ∧ IsCoprime x y ∧ (n:ℤ)=g x y

theorem move_primitive {r s t u x y : ℤ} (h : r*u-s*t=1) (hc : IsCoprime x y) :
    IsCoprime (r*x+s*y) (t*x+u*y) := by
  obtain ⟨a,b,d⟩ := hc
  refine ⟨a*u-b*t,b*r-a*s,?_⟩
  linear_combination (a*x+b*y)*h+d

theorem rep_iff {f : Form} {n : ℕ} :
    represents (ofForm f) n ↔ ∃ x y : ℤ, IsCoprime x y ∧ (n:ℤ)=f x y := by
  constructor
  · rintro ⟨g,x,y,cl,xy,e⟩
    have p : proper f g := Quotient.exact cl.symm
    obtain ⟨r,s,t,u,h,k⟩ := p
    exact ⟨_,_,move_primitive h xy,e.trans (k x y).symm⟩
  · rintro ⟨x,y,h,k⟩
    exact ⟨f,x,y,rfl,h,k⟩

/-- An evaluation uses exactly the membership rule (1.2), a proper
representation by the class, the second primitive norm and the modular
division in (1.3). Invertibility and the square-root identity are derived. -/
def value (C : Class) (q : ℕ) (A B j : ℤ) : Prop :=
  ∃ (u : ℕ) (E F z : ℤ), member q u ∧ represents C u ∧
    IsCoprime E F ∧ (u:ℤ)=E^2+2*F^2 ∧ (u:ℤ) ∣ E-z*F ∧ j=J(A+B*z | u)

theorem division {u E F z : ℤ} (ef : IsCoprime E F) (e : u=E^2+2*F^2)
    (d : u ∣ E-z*F) : IsCoprime F u ∧ u ∣ z^2+2 := by
  obtain ⟨a,b,ab⟩ := ef
  have co : IsCoprime F u := by
    refine ⟨2*a*b*E+b^2*F-2*a^2*F,a^2,?_⟩
    linear_combination a^2*e+(a*E+b*F+1)*ab
  refine ⟨co,?_⟩
  apply (show IsCoprime u (F^2) from co.symm.pow_right).dvd_of_dvd_mul_left
  obtain ⟨k,hk⟩ := d
  refine ⟨1-k*(E+z*F),?_⟩
  linear_combination -e-(E+z*F)*hk

theorem unit_sign {q u : ℕ} {A B z : ℤ} (h : Source q A B) (m : member q u)
    (d : (u:ℤ) ∣ z^2+2) : J(A+B*z | u)^2=1 := by
  obtain ⟨r,s,eq⟩ := member_coprime (by have := h.positive; omega) m
  obtain ⟨k,hk⟩ := d
  have co : IsCoprime (A+B*z) (u:ℤ) := by
    refine ⟨r*(A-B*z),s+r*k*B^2,?_⟩
    linear_combination eq+r*h.norm-r*B^2*hk
  rcases jacobiSym.eq_one_or_neg_one (b:=u) (Int.isCoprime_iff_gcd_eq_one.mp co) with e|e <;>
    rw [e] <;> norm_num

/-- The image of the evaluation rule on the entire proper class is the
singleton specified in Conjecture 4.9. No value on a class is postulated. -/
theorem class49 {q r c : ℕ} {A B : ℤ} (h : Source q A B)
    (disc : (0:ℤ)^2-4*r*c= -8*(q:ℤ)) :
    let C := ofForm (diag r c)
    (∃ u : ℕ, member q u ∧ represents C u) ∧
    J(r | A.natAbs)^2=1 ∧ J(r | A.natAbs)=J(c | A.natAbs) ∧
    (∀ j : ℤ, value C q A B j ↔ j=J(r | A.natAbs)) := by
  have mul : r*c=2*q := by
    have eq : (r:ℤ)*c=2*(q:ℤ) := by nlinarith only [disc]
    exact_mod_cast eq
  obtain ⟨u,x,y,E,F,z,hw,e,k⟩ := printedWitness h mul
  obtain ⟨m,xy,ax,ef,eu,_,d,hz⟩ := hw
  have rep : represents (ofForm (diag r c)) u := rep_iff.mpr ⟨x,y,xy,ax⟩
  refine ⟨⟨u,m,rep⟩,?_,e.symm.trans k,?_⟩
  · rw [← e]
    exact unit_sign h m hz
  intro j
  constructor
  · rintro ⟨v,G,H,s,mv,p,gh,vg,ds,rfl⟩
    obtain ⟨w,t,wt,wv⟩ := rep_iff.mp p
    obtain ⟨co,sq⟩ := division gh vg ds
    exact (every_input h mul ⟨mv,wt,wv,gh,vg,co,ds,sq⟩).1
  · intro eq
    exact ⟨u,E,F,z,m,rep,ef,eu,d,eq.trans e.symm⟩

/-- Select an actual evaluation on a class when an input exists.
We prove below that the choice is immaterial. -/
noncomputable def classJ (C : Class) (q : ℕ) (A B : ℤ)
    (available : ∃ j : ℤ, value C q A B j) : ℤ :=
  Classical.choose available

/-- Conjecture 4.9 with a class, a diagonal representative and the actual
value of (1.5). Every choice, including the supplied input, gives the
same nonzero sign. -/
theorem conjecture49 {q r c : ℕ} {A B : ℤ} {C : Class} (h : Source q A B)
    (cl : C = ofForm (diag r c)) (disc : (0:ℤ)^2-4*r*c= -8*(q:ℤ)) :
    (∃! j : ℤ, value C q A B j) ∧
    (∀ v : ∃ j : ℤ, value C q A B j,
      classJ C q A B v=J(r | A.natAbs) ∧ classJ C q A B v=J(c | A.natAbs) ∧
      (classJ C q A B v=1 ∨ classJ C q A B v= -1)) := by
  subst C
  obtain ⟨_,sq,eq,iff⟩ := class49 h (r:=r) (c:=c) disc
  refine ⟨⟨_,(iff _).mpr rfl,fun j hj => (iff j).mp hj⟩,?_⟩
  intro v
  have ev : classJ _ _ _ _ v=J(r | A.natAbs) := (iff _).mp (Classical.choose_spec v)
  refine ⟨ev,ev.trans eq,?_⟩
  rw [ev]
  have zero : (J(r | A.natAbs)-1)*(J(r | A.natAbs)+1)=0 := by
    linear_combination sq
  rcases mul_eq_zero.mp zero with a|a <;> omega

#print axioms class49
#print axioms conjecture49
end Forms49
end NormFactor
