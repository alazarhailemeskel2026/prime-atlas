import HoleDefs
set_option autoImplicit false

namespace Cube
namespace SharedCoins

variable {n : Nat}

/- W n is the set of shared random seeds. Nonnegative integer weights
   represent arbitrary finite rational laws, with zeroes for unused seeds.
   The sender gets the whole word and sends four bits. The decoder knows
   the seed but sees only those four bits of information about the word. -/
abbrev Writer := W 14 → W 4
abbrev Reader := W 4 → W 14

def failure (write : Writer) (read : Reader) (x : W 14) : Int :=
  ind (5 ≤ dist x (read (write x)))

def weighted (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (x : W 14) : Int := sum n (fun s => w s * failure (a s) (b s) x)

def score (x : W 14) (f : Reader) (i : W 4) := ball (dist x (f i))
def uncovered (x : W 14) (f : Reader) := ind (sum 4 (score x f) = 0)

theorem unavoidable (x : W 14) (a : Writer) (f : Reader) :
    uncovered x f ≤ failure a f x := by
  by_cases h : sum 4 (score x f) = 0
  · have v := term_le_sum (f := score x f) (fun _ => ind_nonneg) (a x)
    rw [h] at v
    have hd : 5 ≤ dist x (f (a x)) := by
      unfold score ball ind at v
      split at v <;> omega
    rw [failure,ind,if_pos hd]
    exact ind_le_one
  · rw [uncovered,ind,if_neg h]
    exact ind_nonneg

theorem deterministicLower (a : Writer) (f : Reader) :
    holes14 f ≤ sum 14 (failure a f) := sum_le (fun x => unavoidable x a f)

/- Explicit finite maximization, breaking ties on the first bit. -/
def best : (n : Nat) → (W n → Int) → W n
 | 0, _ => .nil
 | k+1, f =>
   let u := W.cons false (best k (fun x => f (.cons false x)))
   let v := W.cons true (best k (fun x => f (.cons true x)))
   if f v ≤ f u then u else v

theorem best_max (f : W n → Int) (w : W n) : f w ≤ f (best n f) := by
  induction n with
  | zero => cases w; exact Int.le_refl _
  | succ k ih =>
    cases w with
    | cons a x =>
      have le := ih (fun z => f (.cons a z)) x
      cases a <;> rw [best] <;> split <;> omega

theorem averageLower {m : Int} (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s) (bound : ∀ s, m ≤ holes14 (b s)) :
    m * sum n w ≤ sum 14 (weighted w a b) := by
  unfold weighted
  rw [sum_comm, Int.mul_comm, ← sum_mul]
  refine sum_le ?_
  intro s
  rw [mul_sum]
  exact Int.mul_le_mul_of_nonneg_left (Int.le_trans (bound s)
    (deterministicLower (a s) (b s))) (hw s)

theorem worstLower {m : Int} (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s) (bound : ∀ s, m ≤ holes14 (b s)) :
    ∃ x, m * sum n w ≤ 16384 * weighted w a b x := by
  let x := best 14 (weighted w a b)
  refine ⟨x, Int.le_trans (averageLower w a b hw bound) ?_⟩
  have v : sum 14 (weighted w a b) ≤ sum 14 (fun _ => weighted w a b x) :=
    sum_le (fun y => best_max _ y)
  rw [sum_const] at v
  exact v
/- Equality by random translation. Adding a uniformly chosen binary
   word turns each fixed input into a uniform input, while preserving
   the number of mistakes after reversing the translation. -/
def shift : {n : Nat} → W n → W n → W n
 | _, .nil, .nil => .nil
 | _, .cons a x, .cons b y => .cons (a ^^ b) (shift x y)

theorem shift_dist (x s y : W n) : dist x (shift s y) = dist (shift x s) y := by
  induction x with
  | nil => cases s; cases y; rfl
  | cons a x ih =>
    cases s with
    | cons b s =>
      cases y with
      | cons c y =>
        cases a <;> cases b <;> cases c <;> simp [dist,shift,ih]

theorem shift_sum (x : W n) (f : W n → Int) :
    sum n (fun s => f (shift x s)) = sum n f := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [sum,sum]
    cases a <;> simp only [shift, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true]
    · rw [ih (fun t => f (.cons false t)),ih (fun t => f (.cons true t))]
    · rw [ih (fun t => f (.cons false t)),ih (fun t => f (.cons true t)),Int.add_comm]

def pick (f : Reader) (x : W 14) := best 4 (score x f)

theorem pick_failure (f : Reader) (x : W 14) :
    failure (pick f) f x = uncovered x f := by
  refine Int.le_antisymm ?_ (unavoidable x _ _)
  by_cases hd : 5 ≤ dist x (f (pick f x))
  · have a : ∀ i, score x f i = 0 := by
      intro i
      have v : score x f i ≤ score x f (pick f x) := best_max _ _
      have z : score x f (pick f x) = 0 := by
        unfold score ball ind
        rw [if_neg (by omega)]
      rw [z] at v
      exact Int.le_antisymm v ind_nonneg
    have h : sum 4 (score x f) = 0 := by rw [sum_congr a,sum_const,Int.mul_zero]
    rw [uncovered,ind,if_pos h]
    exact ind_le_one
  · rw [failure,ind,if_neg hd]
    exact ind_nonneg

def translatedWriter (f : Reader) (s x : W 14) := pick f (shift x s)
def translatedReader (f : Reader) (s : W 14) (i : W 4) := shift s (f i)

theorem exactTranslation (f : Reader) (x : W 14) :
    sum 14 (fun s => failure (translatedWriter f s) (translatedReader f s) x)
      = holes14 f := by
  calc
    _ = sum 14 (fun s => uncovered (shift x s) f) := by
      refine sum_congr (fun s => ?_)
      rw [← pick_failure]
      simp only [failure, translatedWriter, translatedReader, shift_dist]
    _ = holes14 f := shift_sum x (fun y => uncovered y f)

/- For every finite rationally weighted randomized scheme there exists
   a single seed whose sixteen guesses, uniformly translated, do at least
   as well in the worst case. Probabilities are cross-multiplied. -/
theorem reduceToTranslation (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s) :
    ∃ s x, ∀ y, sum 14 (fun r =>
      failure (translatedWriter (b s) r) (translatedReader (b s) r) y)
      * sum n w ≤ 16384 * weighted w a b x := by
  let s := best n (fun t => -(holes14 (b t)))
  have h : ∀ t, holes14 (b s) ≤ holes14 (b t) := by
    intro t
    have v : -holes14 (b t) ≤ -holes14 (b s) := best_max (fun t => -(holes14 (b t))) t
    omega
  obtain ⟨x,hx⟩ := worstLower w a b hw h
  refine ⟨s,x,fun y => ?_⟩
  rw [exactTranslation]
  exact hx

#print axioms Cube.SharedCoins.worstLower
#print axioms Cube.SharedCoins.exactTranslation
#print axioms Cube.SharedCoins.reduceToTranslation
end SharedCoins
end Cube

