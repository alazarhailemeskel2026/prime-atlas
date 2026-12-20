import AuditMixed
set_option autoImplicit false
set_option Elab.async false

/-!
# Simultaneous optimality implies a uniform center law

The public seed has arbitrary nonnegative integer weights. Normalizing
by their positive sum includes all finite rational laws. No common
orientation or linearity of the active tables is assumed.

The short paper proof uses parity of all eigenvalues. This formal proof
instead gives an explicit integer inverse for the radial kernel.
-/
namespace Cube.Audit
open Cube.Simplex Cube.SharedCoins Cube.Optimal
namespace Balance
variable {n : Nat}

def count (f : Reader) (x : W 14) := sum 4 (fun i => ind (x = f i))

def extend (u : Nat → Int) (r : Nat) : Int :=
  if r = 14 then u 6 else if r ≤ 3 then u r else 0

theorem shell (f : Reader) (eq : Equidistant (parityCode f)) (x : W 14)
    (u : Nat → Int) (four : u 4 = 0) (five : u 5 = 0) :
    sum 4 (fun i => extend u (dist x (f i))) = u (nearest f x) := by
  have lo := nearest_le_six f eq x
  by_cases six : nearest f x = 6
  · obtain ⟨i,hi⟩ := (six_iff _ eq x).mp six
    have one (j : W 4) : extend u (dist x (f j)) = ind (j=i)*u 6 := by
      by_cases e : j=i
      · subst j
        simp [extend,hi,ind]
      · have a := nearest_le f x j
        have t := (tripleBounds x (f i) (f j)).2.2.2
        have g := (gap f eq i j (Ne.symm e)).1
        have ne : dist x (f j) ≠ 14 := by omega
        have gt : ¬dist x (f j) ≤ 3 := by omega
        simp [extend,ind,ne,gt,e]
    rw [sum_congr one,sum_mul,sum_delta,Int.one_mul,six]
  · have nn (i : W 4) : dist x (f i) ≠ 14 :=
      fun h => six ((six_iff _ eq x).mpr ⟨i,h⟩)
    by_cases small : nearest f x ≤ 3
    · obtain ⟨i,hi⟩ := nearest_hit f x
      have one (j : W 4) : extend u (dist x (f j)) = ind (j=i)*u (nearest f x) := by
        by_cases e : j=i
        · subst j
          simp [extend,ind,← hi,small,show nearest f x ≠ 14 by omega]
        · have t := (tripleBounds x (f i) (f j)).2.2.1
          have g := (gap f eq i j (Ne.symm e)).1
          have gt : ¬dist x (f j) ≤ 3 := by omega
          simp [extend,nn,gt,ind,e]
      rw [sum_congr one,sum_mul,sum_delta,Int.one_mul]
    · have zero (j : W 4) : extend u (dist x (f j)) = 0 := by
        have a := nearest_le f x j
        have gt : ¬dist x (f j) ≤ 3 := by omega
        simp [extend,nn,gt]
      rw [sum_congr zero,sum_const,Int.mul_zero]
      rcases (show nearest f x = 4 ∨ nearest f x = 5 by omega) with h|h
      · rw [h,four]
      · rw [h,five]

def obs (d : Nat) : Int := (d : Int) - 4 - ind (5 ≤ d)

def K : Nat → Int
  | 0 => 3624899785335576
  | 1 => -864803417503773
  | 2 => -156987378597522
  | 3 => 94940997228759
  | 4 => 65037095312640
  | 5 => -37989021140100
  | 6 => -42821179267720
  | 7 => 40768491554700
  | 8 => 27103755777700
  | 9 => -65064051895080
  | 10 => 16424006595252
  | 11 => 121537152548064
  | 12 => -302606166589914
  | 13 => -25521637915092
  | 14 => 3882901842409623
  | _ => 0

private theorem invert : ∀ d : Fin 15, inter K (extend obs) 14 d.val =
    19718226149706513 * ind (d.val=0) := by decide +kernel

theorem inverse (x z : W 14) :
    sum 14 (fun y => K (dist y x) * extend obs (dist y z)) =
    19718226149706513 * ind (x=z) := by
  rw [sum_inter]
  have h := invert ⟨dist x z,Nat.lt_succ_of_le (dist_le _ _)⟩
  simpa only [dist_zero] using h

theorem total (x : W 14) :
    sum 14 (fun y => K (dist y x)) = -33364172842143 := by
  have k := sum_inter K (fun _ => 1) x x
  simp only [Int.mul_one,dist_self] at k
  rw [k]
  decide +kernel

theorem recover (a : Writer) (f : Reader)
    (opt : sum 14 (mistakes a f) = 56768) (x : W 14) :
    sum 14 (fun y => K (dist y x) * obs (dist y (f (a y)))) =
    19718226149706513 * count f x := by
  obtain ⟨sp,h⟩ := (mean_iff a f).mp opt
  have eq := (equality14 f).mp ((characterize14 f).mpr sp)
  have e (y : W 14) : obs (dist y (f (a y))) =
      sum 4 (fun i => extend obs (dist y (f i))) := by
    obtain ⟨i,hi⟩ := nearest_hit f y
    have same : dist y (f (a y)) = nearest f y := by
      have := h y i
      have := nearest_le f y (a y)
      omega
    rw [same,shell f eq y obs (by decide) (by decide)]
  simp only [e,← mul_sum]
  rw [sum_comm]
  simp only [inverse,mul_sum,count]

#print axioms shell
#print axioms recover

theorem hit_saturation (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s)
    (hm : ∀ x, 1024 * weighted w a b x ≤ 43 * sum n w) :
    ∀ x, 1024 * weighted w a b x = 43 * sum n w := by
  apply (sum_tight hm).mp
  have floor := averageLower w a b hw (fun s => lower14 (b s))
  have upper := sum_le hm
  rw [mul_sum,sum_const] at upper
  rw [mul_sum,sum_const]
  omega

theorem centers (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s)
    (hm : ∀ x, 1024 * weighted w a b x ≤ 43 * sum n w)
    (he : ∀ x, 256 * weightedError w a b x ≤ 887 * sum n w)
    (x : W 14) :
    1024 * sum n (fun s => w s * count (b s) x) = sum n w := by
  obtain ⟨eq,opt⟩ := mean_saturation w a b hw he
  let val (s : W n) (y : W 14) := obs (dist y (b s (a s y)))
  have point (y : W 14) :
      1024 * sum n (fun s => w s * val s y) = -591 * sum n w := by
    have miss := hit_saturation w a b hw hm y
    have err := eq y
    change 1024 * sum n (fun s => w s * ((mistakes (a s) (b s) y - 4) -
      failure (a s) (b s) y)) = _
    simp only [Int.mul_sub,sum_sub,sum_mul]
    unfold weighted at miss
    unfold weightedError at err
    omega
  have single (s : W n) :
      sum 14 (fun y => K (dist y x) * (1024 * (w s * val s y))) =
      19718226149706513 * (1024 * (w s * count (b s) x)) := by
    by_cases pos : 0 < w s
    · have same (y : W 14) : K (dist y x) * (1024 * (w s * val s y)) =
          1024 * (w s * (K (dist y x) * val s y)) := by
        rw [Int.mul_left_comm (K (dist y x)) 1024,Int.mul_left_comm (K (dist y x)) (w s)]
      have u : sum 14 (fun y => K (dist y x) * val s y) =
          19718226149706513 * count (b s) x := recover _ _ (opt s pos) x
      rw [sum_congr same,mul_sum,mul_sum,u,Int.mul_left_comm (w s) 19718226149706513,
        Int.mul_left_comm 1024 19718226149706513]
    · have := hw s
      have z : w s = 0 := by omega
      simp [z,sum_const]
  have all := sum_congr single
  rw [sum_comm] at all
  simp only [mul_sum,point,sum_mul,total] at all
  omega

theorem weight_bound (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s)
    (hm : ∀ x, 1024 * weighted w a b x ≤ 43 * sum n w)
    (he : ∀ x, 256 * weightedError w a b x ≤ 887 * sum n w)
    (s : W n) : 1024 * w s ≤ sum n w := by
  let i : W 4 := .cons false (.cons false (.cons false (.cons false .nil)))
  let x := b s i
  have hit : 1 ≤ count (b s) x := by
    have lo := term_le_sum (f := fun j => ind (x=b s j)) (fun _ => ind_nonneg) i
    change ind (x=x) ≤ count (b s) x at lo
    simpa only [ind,↓reduceIte] using lo
  have one := Int.mul_le_mul_of_nonneg_left hit (hw s)
  have lo := term_le_sum (f := fun j => w j * count (b j) x)
    (fun j => Int.mul_nonneg (hw j) (sum_nonneg (fun _ => ind_nonneg))) s
  have c := centers w a b hw hm he x
  rw [Int.mul_one] at one
  omega

#print axioms centers
#print axioms weight_bound

theorem evaluate (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s)
    (hm : ∀ x, 1024 * weighted w a b x ≤ 43 * sum n w)
    (he : ∀ x, 256 * weightedError w a b x ≤ 887 * sum n w)
    (x : W 14) (u : Nat → Int) (four : u 4 = 0) (five : u 5 = 0) :
    1024 * sum n (fun s => w s * u (dist x (b s (a s x)))) =
    sum n w * sum 14 (fun y => extend u (dist x y)) := by
  have expand (s : W n) : sum 14 (fun y => count (b s) y * extend u (dist x y)) =
      sum 4 (fun i => extend u (dist x (b s i))) := by
    simp only [count,← sum_mul]
    rw [sum_comm]
    apply sum_congr
    intro i
    have t (y : W 14) : ind (y=b s i)*extend u (dist x y) =
        ind (y=b s i)*extend u (dist x (b s i)) := by
      by_cases e : y = b s i <;> simp [ind,e]
    rw [sum_congr t,sum_mul,sum_delta,Int.one_mul]
  have part (s : W n) :
      w s * u (dist x (b s (a s x))) = sum 14 (fun y =>
        (w s * count (b s) y) * extend u (dist x y)) := by
    by_cases pos : 0 < w s
    · have opt := (mean_saturation w a b hw he).2 s pos
      obtain ⟨sp,h⟩ := (mean_iff _ _).mp opt
      have eq := (equality14 _).mp ((characterize14 _).mpr sp)
      obtain ⟨i,hi⟩ := nearest_hit (b s) x
      have same : dist x (b s (a s x)) = nearest (b s) x := by
        have := h x i
        have := nearest_le (b s) x (a s x)
        omega
      simp only [Int.mul_assoc (w s),mul_sum,expand,shell _ eq x u four five,same]
    · have := hw s
      have z : w s = 0 := by omega
      simp [z,sum_const]
  rw [sum_congr part,sum_comm,← mul_sum,← mul_sum]
  apply sum_congr
  intro y
  rw [sum_mul,← Int.mul_assoc,centers w a b hw hm he y]

def layers (w : W n → Int) (a : W n → Writer) (b : W n → Reader) (x : W 14) (d : Nat) :=
  sum n (fun s => w s * ind (dist x (b s (a s x)) = d))

def test (d r : Nat) := ind (r=d) - ind (4=d) - ind (5≤r) * (ind (5=d) - ind (4=d))

theorem normalize (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s)
    (hm : ∀ x, 1024 * weighted w a b x ≤ 43 * sum n w)
    (he : ∀ x, 256 * weightedError w a b x ≤ 887 * sum n w)
    (x : W 14) (d : Nat) :
    1024 * layers w a b x d = sum n w *
      (sum 14 (fun y => extend (test d) (dist x y)) + 1024 * ind (4=d) +
        43 * (ind (5=d)-ind (4=d))) := by
  have four : test d 4 = 0 := by simp [test,ind]
  have five : test d 5 = 0 := by simp [test,ind]
  have v := evaluate w a b hw hm he x (test d) four five
  have e := hit_saturation w a b hw hm x
  let g (s : W n) := dist x (b s (a s x))
  have alg (s : W n) : w s * test d (g s) =
      w s * ind (g s=d) - w s * ind (4=d) -
      w s * ind (5≤g s) * (ind (5=d) - ind (4=d)) := by
    rw [test,Int.mul_sub,Int.mul_sub,Int.mul_assoc (w s) (ind (5≤g s))]
  rw [sum_congr alg,sum_sub,sum_sub,sum_mul,sum_mul] at v
  change 1024 * (layers w a b x d - sum n w * ind (4=d) -
    weighted w a b x * (ind (5=d) - ind (4=d))) =
    sum n w * sum 14 (fun y => extend (test d) (dist x y)) at v
  rw [Int.mul_add,Int.mul_add]
  by_cases h : 4=d <;> by_cases k : 5=d <;> simp only [ind,h,k,↓reduceIte] at v ⊢ <;> omega

#print axioms evaluate
#print axioms normalize

theorem joint_histogram (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s)
    (hm : ∀ x, 1024 * weighted w a b x ≤ 43 * sum n w)
    (he : ∀ x, 256 * weightedError w a b x ≤ 887 * sum n w)
    (x : W 14) (d : Nat) :
    16384 * sum n (fun s => w s * ind (dist x (b s (a s x)) = d)) =
      sum n w * optimumHist d := by
  let unit : W 10 → Int := fun _ => 1
  have amount : sum 10 unit = 1024 := by simp [unit,sum_const]
  have m (y : W 14) : 1024 * weighted unit send receive y ≤ 43 * sum 10 unit := by
    have v : weighted unit send receive y = 43 := by
      simpa only [weighted,unit,Int.one_mul,failures] using uniform_hits y
    rw [amount,v]
    decide
  have e (y : W 14) : 256 * weightedError unit send receive y ≤ 887 * sum 10 unit := by
    have v : weightedError unit send receive y = 3548 := by
      simpa only [weightedError,unit,Int.one_mul,errors] using uniform_errors y
    rw [amount,v]
    decide
  have ref := normalize unit send receive (fun _ => by show (0:Int) ≤ 1; decide) m e x d
  have p : 16 * layers unit send receive x d = optimumHist d := by
    simpa only [layers,unit,Int.one_mul] using uniform_hist x d
  rw [amount] at ref
  have shape : optimumHist d = 16 *
      (sum 14 (fun y => extend (test d) (dist x y)) + 1024 * ind (4=d) +
        43 * (ind (5=d)-ind (4=d))) := by omega
  change 16384 * layers w a b x d = _
  rw [shape,Int.mul_left_comm (sum n w) 16,← normalize w a b hw hm he x d]
  omega

#print axioms joint_histogram
end Balance
end Cube.Audit
