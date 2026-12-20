import AuditRules
set_option autoImplicit false
set_option Elab.async false

/-!
# Ten independent shared fair bits are necessary and sufficient
The sender transmits exactly four bits. The uniform shared seed is
independent of the target and is not part of that four-bit message.
-/
namespace Cube.Audit
open Cube.Simplex Cube.SharedCoins Cube.Optimal
variable {n m : Nat}

def failures (a : W n → Writer) (b : W n → Reader) (x : W 14) :=
  sum n (fun s => failure (a s) (b s) x)

def errors (a : W n → Writer) (b : W n → Reader) (x : W 14) :=
  sum n (fun s => mistakes (a s) (b s) x)

theorem fair_necessary (a : W n → Writer) (b : W n → Reader)
    (bound : ∀ x, 1024 * failures a b x ≤ 43 * (2:Int)^n) : 10 ≤ n := by
  obtain ⟨x,h⟩ := minimax_misses (fun _ => 1) a b (fun _ => (show (0:Int) ≤ 1 by decide))
  simp only [weighted,Int.one_mul,sum_const,Int.mul_one] at h
  change 43 * (2:Int)^n ≤ 1024 * failures a b x at h
  have e := Int.le_antisymm h (bound x)
  have check : ∀ j : Fin 10, (43 * (2:Int)^j.val) % 1024 ≠ 0 := by decide +kernel
  by_cases hn : n < 10
  · have v : (43 * (2:Int)^n) % 1024 ≠ 0 := check ⟨n,hn⟩
    rw [e] at v
    omega
  · omega

private def paste {n : Nat} : {m : Nat} → W m → W n → W (n+m)
  | 0,.nil,y => y
  | _+1,.cons b x,y => .cons b (paste x y)

private theorem pieces (n m : Nat) (x : W (n+m)) :
    ∃ u : W m, ∃ v : W n, x = paste u v := by
  induction m with
  | zero => exact ⟨.nil,x,rfl⟩
  | succ m ih =>
    cases x with | cons b y =>
    obtain ⟨u,v,e⟩ := ih y
    exact ⟨.cons b u,v,by rw [e];rfl⟩

private theorem split_sum (n m : Nat) (f : W (n+m) → Int) :
    sum (n+m) f = sum m (fun u => sum n (fun v => f (paste u v))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sum ((n+m)+1) f = _
    rw [sum,ih,ih,sum]; rfl

private theorem pasteXor (a b : W m) (x y : W n) :
    shift (paste a x) (paste b y) = paste (shift a b) (shift x y) := by
  induction a with
  | nil => cases b; rfl
  | cons c a ih => cases b; simp only [paste, shift, ih]

private theorem xor_zero (x : W n) : shift x (repeatBit false n) = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [repeatBit, shift, Bool.xor_false, ih]

private theorem xor_self (x : W n) : shift x x = repeatBit false n := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [shift,repeatBit,ih]

private theorem xor_swap (x y : W n) : shift x y = shift y x := by
  induction x with
  | nil => cases y; rfl
  | cons b x ih => cases y; simp only [shift, Bool.xor_comm (x:=b), ih]

-- Place the four independent coordinates first.
private def tail : W 4 → W 10
  | .cons a (.cons b (.cons c (.cons d .nil))) =>
      .cons (a ^^ b) (.cons (a ^^ c) (.cons (b ^^ c) (.cons (a ^^ b ^^ c)
      (.cons (a ^^ d) (.cons (b ^^ d) (.cons (a ^^ b ^^ d)
      (.cons (c ^^ d) (.cons (a ^^ c ^^ d) (.cons (b ^^ c ^^ d) .nil)))))))))

def systematic (i : W 4) : W 14 := paste i (tail i)
def representative (y : W 10) : W 14 := paste (repeatBit false 4) y

private def arg (a b c d : Bool) : W 4 := .cons a (.cons b (.cons c (.cons d .nil)))

private theorem four (i : W 4) : ∃ a b c d, i = arg a b c d := by
  cases i with | cons a i =>
  cases i with | cons b i =>
  cases i with | cons c i =>
  cases i with | cons d i =>
  cases i
  exact ⟨a,b,c,d,rfl⟩

private theorem table : ∀ a b c d u v w t : Bool,
    let i := arg a b c d
    let j := arg u v w t
    shift (systematic i) (systematic j) = systematic (shift i j) ∧
    (i ≠ j → dist (appendParity (systematic i)) (appendParity (systematic j)) = 8) := by
  decide +kernel

private theorem row (i j : W 4) :
    shift (systematic i) (systematic j) = systematic (shift i j) ∧
    (i ≠ j → dist (appendParity (systematic i)) (appendParity (systematic j)) = 8) := by
  obtain ⟨a,b,c,d,rfl⟩ := four i
  obtain ⟨u,v,w,t,rfl⟩ := four j
  exact table a b c d u v w t

theorem systematic_eq : Equidistant (parityCode systematic) := fun i j => (row i j).2

private theorem invariant (x : W 14) (i : W 4) :
    nearest systematic (shift x (systematic i)) = nearest systematic x := by
  obtain ⟨j,hj⟩ := nearest_hit systematic x
  obtain ⟨k,hk⟩ := nearest_hit systematic (shift x (systematic i))
  have lo := nearest_le systematic x (shift i k)
  have hi := nearest_le systematic (shift x (systematic i)) (shift i j)
  rw [← (row i k).1,shift_dist] at lo
  rw [← (row i j).1,shift_dist] at hi
  have back : shift (shift x (systematic i)) (systematic i) = x := by
    generalize systematic i = y
    suffices ∀ n, ∀ a b : W n, shift (shift a b) b = a from this _ x y
    intro n a
    induction a with
    | nil => intro b; cases b; rfl
    | cons h u ih =>
      intro b
      cases b with | cons g v =>
      cases h <;> cases g <;> simp [shift,ih]
  rw [back] at hi
  omega

private theorem same (u : Nat → Int) (i : W 4) :
    sum 10 (fun s => u (nearest systematic (paste i s))) =
    sum 10 (fun s => u (nearest systematic (representative s))) := by
  have e (s : W 10) : nearest systematic (paste i s) =
      nearest systematic (representative (shift (tail i) s)) := by
    rw [← invariant (paste i s) i]
    change nearest systematic (shift (paste i s) (paste i (tail i))) = _
    rw [pasteXor, xor_self, xor_swap s]
    rfl
  simp only [e]
  exact shift_sum (tail i) (fun t => u (nearest systematic (representative t)))

theorem quotient_sum (x : W 14) (u : Nat → Int) :
    16 * sum 10 (fun s => u (nearest systematic (shift x (representative s)))) =
      sum 14 (fun y => u (nearest systematic y)) := by
  obtain ⟨i,t,rfl⟩ := pieces 10 4 x
  have e (s : W 10) : shift (paste i t) (representative s) = paste i (shift t s) := by
    rw [representative,pasteXor,xor_zero]
  simp only [e]
  rw [shift_sum t (fun v => u (nearest systematic (paste i v))),same,
    split_sum 10 4 (fun y => u (nearest systematic y))]
  simp only [same,sum_const]
  rfl

def send (s : W 10) : Writer := nearestWriter systematic (representative s)
def receive (s : W 10) : Reader := translatedReader systematic (representative s)

theorem uniform_hits (x : W 14) : failures send receive x = 43 := by
  have h := quotient_sum x (fun d => ind (5 ≤ d))
  rw [nearest_holes,(equality14 systematic).mpr systematic_eq] at h
  unfold failures
  simp only [SharedCoins.failure,send,receive,translated_nearest]
  omega

theorem uniform_errors (x : W 14) : errors send receive x = 3548 := by
  have h := quotient_sum x (fun d => (d : Int))
  change _ = totalError systematic at h
  rw [mean_equidistant systematic systematic_eq] at h
  unfold errors
  simp only [mistakes,send,receive,translated_nearest]
  omega

theorem uniform_hist (x : W 14) (d : Nat) :
    16 * sum 10 (fun s => ind (dist x (receive s (send s x)) = d)) = optimumHist d := by
  simp only [send,receive,translated_nearest]
  exact (quotient_sum x (fun k => ind (k = d))).trans (hist_eq systematic systematic_eq d)

theorem fair_sufficient :
    ∃ (a : W 10 → Writer) (b : W 10 → Reader), ∀ x,
      failures a b x = 43 ∧ errors a b x = 3548 :=
  ⟨send, receive, fun x => ⟨uniform_hits x, uniform_errors x⟩⟩

#print axioms fair_necessary
#print axioms systematic_eq
#print axioms quotient_sum
#print axioms uniform_hist
#print axioms fair_sufficient
end Cube.Audit
