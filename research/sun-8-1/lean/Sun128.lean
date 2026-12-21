import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.Rat

/-!
# The discriminant -128 obstruction in Sun's Conjecture 8.1

The proof uses the explicit determinant-one action on integral binary forms.
All forms, all changes of variables and all prospective cardinalities are quantified.
No reduction theorem or tabulated class number is assumed.
-/

namespace Sun128
set_option autoImplicit false

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace Form

def eval (f : Form) (x y : ℤ) := f.a * x^2 + f.b * x * y + f.c * y^2

def disc (f : Form) := f.b^2 - 4 * f.a * f.c

/-- No positive common divisor greater than one. -/
def primitive (f : Form) : Prop :=
  ∀ t : ℤ, 1 < t → t ∣ f.a → t ∣ f.b → t ∣ f.c → False

/-- For a negative discriminant, the positive sign on the leading coefficient
selects the positive definite forms. See the completed square identity below. -/
def good (f : Form) : Prop := 0 < f.a ∧ f.disc = -128 ∧ f.primitive

/-- The alternative convention [a,2b,c] does not restrict this discriminant. -/
theorem middle_even {f : Form} (hf : f.disc = -128) : 2 ∣ f.b := by
  unfold disc at hf
  by_contra h
  have odd : f.b = 2*(f.b / 2)+1 := by omega
  have sq : f.b^2 = (2*(f.b / 2)+1)^2 := congrArg (fun x : ℤ => x^2) odd
  have impossible : (4:ℤ) ∣ 1 :=
    ⟨f.a*f.c-32-(f.b/2)^2-(f.b/2),by linarith⟩
  exact (by decide : ¬(4:ℤ) ∣ 1) impossible

/-- Coefficients after replacing (x,y) by (px+qy,rx+sy). -/
def change (f : Form) (p q r s : ℤ) : Form :=
  ⟨f.eval p r, 2*f.a*p*q + f.b*(p*s+q*r) + 2*f.c*r*s, f.eval q s⟩

theorem eval_change (f : Form) (p q r s x y : ℤ) :
    (f.change p q r s).eval x y = f.eval (p*x+q*y) (r*x+s*y) := by
  simp only [eval, change]
  ring

theorem disc_change (f : Form) (p q r s : ℤ) :
    (f.change p q r s).disc = (p*s-q*r)^2 * f.disc := by
  simp only [disc, change, eval]
  ring

theorem comp (f : Form) (p q r s u v w z : ℤ) :
    (f.change p q r s).change u v w z =
    f.change (p*u+q*w) (p*v+q*z) (r*u+s*w) (r*v+s*z) := by
  simp only [change, eval]
  congr 1 <;> ring

theorem identity (f : Form) : f.change 1 0 0 1 = f := by
  simp [change, eval]

def proper (f g : Form) : Prop :=
  ∃ p q r s : ℤ, p*s-q*r=1 ∧ f.change p q r s = g

theorem refl (f : Form) : f.proper f := ⟨1,0,0,1,by decide,identity f⟩

theorem symm {f g : Form} (h : f.proper g) : g.proper f := by
  obtain ⟨p,q,r,s,hd,rfl⟩ := h
  refine ⟨s,-q,-r,p,by linarith,?_⟩
  rw [comp, show p*s+q*(-r)=1 by linarith,
    show p*(-q)+q*p=0 by ring, show r*s+s*(-r)=0 by ring,
    show r*(-q)+s*p=1 by linarith, identity]

theorem trans {f g h : Form} (a : f.proper g) (b : g.proper h) : f.proper h := by
  obtain ⟨p,q,r,s,hd,rfl⟩ := a
  obtain ⟨u,v,w,z,he,rfl⟩ := b
  refine ⟨p*u+q*w,p*v+q*z,r*u+s*w,r*v+s*z,?_,(comp ..).symm⟩
  calc
    _ = (p*s-q*r)*(u*z-v*w) := by ring
    _ = 1 := by rw [hd,he]; decide

theorem complete {f : Form} (hd : f.disc = -128) (x y : ℤ) :
    4*f.a*f.eval x y = (2*f.a*x+f.b*y)^2 + 128*y^2 := by
  unfold eval
  calc
    _ = (2*f.a*x+f.b*y)^2 - f.disc*y^2 := by unfold disc; ring
    _ = _ := by rw [hd]; ring

theorem positive {f : Form} (ha : 0 < f.a) (hd : f.disc = -128)
    {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < f.eval x y := by
  have eq := complete hd x y
  by_cases hy : y = 0
  · have hx : x ≠ 0 := h.resolve_right (not_not.mpr hy)
    simp only [eval, hy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact mul_pos ha (sq_pos_of_ne_zero hx)
  · have hpos : 0 < 4*f.a*f.eval x y := by
      rw [eq]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by decide) (sq_pos_of_ne_zero hy))
    exact pos_of_mul_pos_right hpos (by omega)

theorem stable {f g : Form} (hf : f.good) (h : f.proper g) : g.good := by
  have inv := symm h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,q,r,s,det,rfl⟩ := h
    apply positive hf.1 hf.2.1
    by_cases hp : p=0
    · right; intro hr; simp [hp,hr] at det
    · exact Or.inl hp
  · obtain ⟨p,q,r,s,det,rfl⟩ := h
    rw [disc_change, det, hf.2.1]; decide
  · obtain ⟨p,q,r,s,_,eq⟩ := inv
    intro t ht ha hb hc
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    obtain ⟨k,hk⟩ := hc
    apply hf.2.2 t ht
    · refine ⟨i*p^2+j*p*r+k*r^2,?_⟩
      rw [← eq]; simp only [change,eval,hi,hj,hk]; ring
    · refine ⟨2*i*p*q+j*(p*s+q*r)+2*k*r*s,?_⟩
      rw [← eq]; simp only [change,eval,hi,hj,hk]; ring
    · refine ⟨i*q^2+j*q*s+k*s^2,?_⟩
      rw [← eq]; simp only [change,eval,hi,hj,hk]; ring

/-- The usual reduced-form convention, including both boundary cases. -/
def reduced (f : Form) : Prop :=
  -f.a ≤ f.b ∧ f.b ≤ f.a ∧ f.a ≤ f.c ∧
  ((f.b = -f.a ∨ f.b = f.a ∨ f.a = f.c) → 0 ≤ f.b)

/-- Pick the smallest leading coefficient, then shear the second column to put
the middle coefficient in the half-open interval (-a,a]. -/
theorem bounded_rep {f : Form} (hf : f.good) :
    ∃ g, f.proper g ∧ -g.a < g.b ∧ g.b ≤ g.a ∧ g.a ≤ g.c := by
  classical
  let P : ℕ → Prop := fun n => ∃ g : Form, f.proper g ∧ g.a.toNat = n
  have h : ∃ n, P n := ⟨_,f,refl f,rfl⟩
  obtain ⟨g,hfg,he⟩ := Nat.find_spec h
  have hg := stable hf hfg
  have ha := hg.1
  have h2 : 0 < 2*g.a := by omega
  let t := (g.a-g.b)/(2*g.a)
  let k := g.change 1 t 0 1
  have hk : g.proper k := ⟨1,t,0,1,by ring,rfl⟩
  have ka : k.a = g.a := by simp [k,change,eval]
  have kb : k.b = g.a - (g.a-g.b) % (2*g.a) := by
    have hh := Int.mul_ediv_add_emod (g.a-g.b) (2*g.a)
    simp only [k,change,t]
    linarith
  have upper := Int.emod_lt_of_pos (g.a-g.b) h2
  have lower := Int.emod_nonneg (g.a-g.b) (ne_of_gt h2)
  refine ⟨k,trans hfg hk,by omega,by omega,?_⟩
  have swap : k.proper (k.change 0 (-1) 1 0) := ⟨0,-1,1,0,by decide,rfl⟩
  have rel := trans (trans hfg hk) swap
  have hmin : Nat.find h ≤ k.c.toNat := Nat.find_min' h ⟨_,rel,by simp [change,eval]⟩
  have hc := (stable hf rel).1
  simp [change,eval] at hc
  omega

/-- Four concrete integral forms, indexed by 0, 1, 2, 3. -/
def rep (i : Fin 4) : Form :=
  if i = 0 then ⟨1,0,32⟩
  else if i = 1 then ⟨3,-2,11⟩
  else if i = 2 then ⟨3,2,11⟩
  else ⟨4,4,9⟩

theorem rep_values : rep 0 = ⟨1,0,32⟩ ∧ rep 1 = ⟨3,-2,11⟩ ∧
    rep 2 = ⟨3,2,11⟩ ∧ rep 3 = ⟨4,4,9⟩ := by decide

theorem rep_data : ∀ i : Fin 4, let f := rep i
    0 < f.a ∧ f.a ≤ 4 ∧ f.disc = -128 ∧ -f.a < f.b ∧ f.b ≤ f.a ∧
    f.a < f.c ∧ (f.a = 1 ∨ f.a + f.b = 1 ∨ f.a - f.b = 1 ∨ f.c - 2*f.a = 1) := by
  decide

theorem rep_good (i : Fin 4) : (rep i).good := by
  obtain ⟨ha,_,hd,_,_,_,one⟩ := rep_data i
  refine ⟨ha,hd,?_⟩
  intro d h ha hb hc
  have h1 : d ∣ 1 := by
    rcases one with e|e|e|e
    · rwa [← e]
    · rw [← e]; exact Int.dvd_add ha hb
    · rw [← e]; exact Int.dvd_sub ha hb
    · rw [← e]; exact Int.dvd_sub hc (dvd_mul_of_dvd_right ha 2)
  have h2 := Int.eq_one_of_dvd_one (by omega) h1
  omega

theorem rep_reduced (i : Fin 4) : (rep i).reduced := by
  obtain ⟨ha,_,_,hl,hu,hc,_⟩ := rep_data i
  refine ⟨hl.le,hu,hc.le,?_⟩
  omega

theorem small {f : Form} (hf : f.good) (hl : -f.a ≤ f.b)
    (hu : f.b ≤ f.a) (hc : f.a ≤ f.c) : f.a ≤ 6 := by
  have ha := hf.1
  have hd := hf.2.1
  unfold disc at hd
  have h1 : f.b^2 ≤ f.a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ f.a + f.b by omega)]
  have h2 : 3*f.a^2 ≤ 128 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hc)]
  by_contra hx
  have h7 : 0 ≤ f.a - 7 := by omega
  nlinarith [mul_nonneg h7 (show 0 ≤ f.a + 7 by omega)]

/-- A bounded integer calculation once the coefficient bounds are proved. -/
private theorem enumeration : ∀ i : Fin 7, ∀ j : Fin 13,
    let a := (i.val : ℤ)
    let b := (j.val : ℤ)-6
    let c := (b^2+128)/(4*a)
    0 < a → -a < b → b ≤ a → a ≤ c → b^2-4*a*c = -128 →
    ¬(2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c) →
    ∃ k : Fin 4, rep k = ⟨a,b,c⟩ := by
  decide +kernel

theorem listed {f : Form} (hf : f.good) (hl : -f.a < f.b)
    (hu : f.b ≤ f.a) (hc : f.a ≤ f.c) : ∃ k : Fin 4, rep k = f := by
  have hn := small hf hl.le hu hc
  have ha := hf.1
  have hd := hf.2.1
  unfold disc at hd
  have he : (f.b^2+128)/(4*f.a) = f.c :=
    Int.ediv_eq_of_eq_mul_right (by omega) (by linarith)
  let i : Fin 7 := ⟨f.a.toNat,by omega⟩
  let j : Fin 13 := ⟨(f.b+6).toNat,by omega⟩
  have hi : (i.val : ℤ) = f.a := by dsimp [i]; omega
  have hj : (j.val : ℤ)-6 = f.b := by dsimp [j]; omega
  have e := enumeration i j
  dsimp only at e
  rw [hi,hj,he] at e
  exact e ha hl hu hc hd (fun h => hf.2.2 2 (by decide) h.1 h.2.1 h.2.2)

theorem reduced_iff (f : Form) :
    f.good ∧ f.reduced ↔ ∃ k : Fin 4, rep k = f := by
  constructor
  · rintro ⟨hf,hl,hu,hc,hb⟩
    have ha := hf.1
    apply listed hf _ hu hc
    by_cases h : f.b = -f.a
    · have := hb (Or.inl h); omega
    · omega
  · rintro ⟨k,rfl⟩
    exact ⟨rep_good k,rep_reduced k⟩

theorem existence {f : Form} (hf : f.good) : ∃ i, f.proper (rep i) := by
  obtain ⟨g,hg,hl,hu,hc⟩ := bounded_rep hf
  obtain ⟨i,rfl⟩ := listed (stable hf hg) hl hu hc
  exact ⟨i,hg⟩

theorem index : ∀ i j : Fin 4,
    (rep i).a = (rep j).a → (rep i).b = (rep j).b → i = j := by decide

theorem distinct {i j : Fin 4} (h : (rep i).proper (rep j)) : i = j := by
  obtain ⟨p,q,r,s,det,e⟩ := h
  obtain ⟨ha,h4,hd,hl,hu,_,_⟩ := rep_data i
  obtain ⟨ha',h4',_,hl',hu',_,_⟩ := rep_data j
  have e1 := congrArg a e
  have e2 := congrArg b e
  simp only [change] at e1 e2
  have L := complete hd p r
  rw [e1] at L
  have h16 : (rep i).a * (rep j).a ≤ 4*4 :=
    mul_le_mul h4 h4' ha'.le (by decide)
  have hr : r = 0 := by
    by_contra hne
    have hs := sq_pos_of_ne_zero hne
    have h1 : (1:ℤ) ≤ r^2 := by omega
    nlinarith [sq_nonneg (2*(rep i).a*p+(rep i).b*r)]
  subst r
  simp only [mul_zero,sub_zero] at det
  have hp : p = 1 ∨ p = -1 := by
    by_cases h : 0 ≤ p
    · exact Or.inl (Int.eq_one_of_dvd_one h ⟨s,det.symm⟩)
    · have h1 : -p ∣ (1:ℤ) := ⟨-s,by rw [neg_mul_neg,det]⟩
      have h2 := Int.eq_one_of_dvd_one (by omega) h1
      omega
  have hp2 : p^2 = 1 := by rcases hp with h|h <;> rw [h] <;> decide
  simp only [eval, hp2, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at e1
  simp only [det, mul_one, mul_zero, zero_mul, add_zero] at e2
  have hdiv : 2*(rep i).a ∣ (rep j).b - (rep i).b := ⟨p*q,by linarith⟩
  have heq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
  exact index i j e1 (by omega)

end Form

/-- Proper classes of primitive positive definite integral forms for D < 0.
For other D we use the same definition with a positive leading coefficient.
Only D = -128 occurs in the obstruction. -/
def forms (D : ℤ) := {f : Form // 0 < f.a ∧ f.disc = D ∧ f.primitive}

def changeOfVariables (D : ℤ) : Setoid (forms D) where
  r f g := Form.proper f.val g.val
  iseqv := ⟨fun f => Form.refl f.val, fun h => Form.symm h,
    fun h k => Form.trans h k⟩

abbrev H (D : ℤ) := Quotient (changeOfVariables D)
noncomputable def classNumber (D : ℤ) : ℕ := Nat.card (H D)

def classes (i : Fin 4) : H (-128) :=
  Quotient.mk (changeOfVariables (-128)) ⟨Form.rep i, Form.rep_good i⟩

theorem class_bijection : Function.Bijective classes := by
  constructor
  · intro i j h
    exact Form.distinct (Quotient.exact h)
  · intro q
    refine Quotient.inductionOn q ?_
    intro f
    obtain ⟨i,hi⟩ := Form.existence f.property
    exact ⟨i,Quotient.sound (Form.symm hi)⟩

noncomputable def fourClasses : Fin 4 ≃ H (-128) :=
  Equiv.ofBijective classes class_bijection

theorem class_number_128 : classNumber (-128) = 4 :=
  (Nat.card_congr fourClasses).symm.trans (Nat.card_fin 4)

def square (n : ℤ) : Prop := ∃ t : ℤ, t^2 = n

def assumptions (m n d : ℤ) : Prop :=
  m^2 - d*n^2 = 4 ∧ ¬square (2-m) ∧ ¬square (2+m)

theorem hypotheses : assumptions 6 4 2 := by
  refine ⟨by decide,?_,?_⟩
  · rintro ⟨x,h⟩
    linarith [sq_nonneg x]
  · rintro ⟨x,h⟩
    by_cases hl : x ≤ -3
    · nlinarith [mul_nonneg (show 0 ≤ -x-3 by omega) (show 0 ≤ -x+3 by omega)]
    by_cases hu : 3 ≤ x
    · nlinarith [mul_nonneg (show 0 ≤ x-3 by omega) (show 0 ≤ x+3 by omega)]
    nlinarith [mul_nonneg (show 0 ≤ 2-x by omega) (show 0 ≤ 2+x by omega)]

/-- The one branch of Table 4 used here. -/
def tableRow (n d : ℤ) : Prop := d % 4 = 2 ∧ 4 ∣ n ∧ ¬8 ∣ n

theorem row_4_2 : tableRow 4 2 := ⟨by decide,by decide,by decide⟩

theorem obstruction (K : ℕ) :
    assumptions 6 4 2 ∧ tableRow 4 2 ∧ classNumber (-4 * 4^2 * 2) = 4 ∧
    8*K ≠ classNumber (-4 * 4^2 * 2) := by
  rw [show (-4 * 4^2 * 2 : ℤ) = -128 by decide, class_number_128]
  exact ⟨hypotheses,row_4_2,rfl,by omega⟩

/-- The claimed formula is impossible for any natural-number-valued count.
This includes the cardinality of ANY set of classes. Only the single value
δ(4,2) of the table is needed. -/
theorem no_eighth (δ : ℤ → ℤ → ℤ) (hδ : ∀ n d, tableRow n d → δ n d = 4)
    (count : ℤ → ℤ → ℤ → ℕ) :
    ¬ ∀ m n d : ℤ, assumptions m n d →
      8 * count m n d = classNumber (-4 * (δ n d)^2 * d) := by
  intro h
  have bad := h 6 4 2 hypotheses
  rw [hδ 4 2 row_4_2] at bad
  exact (obstruction _).2.2.2 bad

/-- The rational-number version for arbitrary subsets of the form classes.
There is no need to evaluate the defining quartic symbol of the subset. -/
theorem no_eighth_of_classes
    (δ : ℤ → ℤ → ℤ) (hδ : ∀ n d, tableRow n d → δ n d = 4)
    (N : ∀ _m n d : ℤ, Set (H (-4 * (δ n d)^2 * d))) :
    ¬ ∀ m n d : ℤ, assumptions m n d →
      (Nat.card ↥(N m n d) : ℚ) =
      (1:ℚ)/8 * classNumber (-4 * (δ n d)^2 * d) := by
  intro h
  apply no_eighth δ hδ (fun m n d => Nat.card ↥(N m n d))
  intro m n d h0
  have hr : ((8 * Nat.card ↥(N m n d) : ℕ) : ℚ) =
      (classNumber (-4 * (δ n d)^2 * d) : ℚ) := by
    rw [Nat.cast_mul, h m n d h0]
    norm_num
    ring
  exact Nat.cast_injective hr

#print axioms Form.reduced_iff
#print axioms class_bijection
#print axioms class_number_128
#print axioms obstruction
#print axioms no_eighth
#print axioms no_eighth_of_classes

end Sun128

