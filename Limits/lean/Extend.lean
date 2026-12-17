import Dist
set_option autoImplicit false

namespace Cube

/- The only decisions below are finite searches over binary words.
   Split on the first bit, with a single candidate at length zero. -/
private def search : (n : Nat) → (p : W n → Prop) → [DecidablePred p] → Decidable (∃ x, p x)
 | 0, _, h =>
   match h .nil with
   | .isTrue ok => .isTrue ⟨.nil,ok⟩
   | .isFalse bad => .isFalse (fun ⟨.nil,u⟩ => bad u)
 | n+1, p, h =>
   match @search n (fun x => p (.cons false x)) (fun x => h (.cons false x)) with
   | .isTrue found => .isTrue (found.elim fun x ok => ⟨.cons false x,ok⟩)
   | .isFalse nf =>
     match @search n (fun x => p (.cons true x)) (fun x => h (.cons true x)) with
     | .isTrue found => .isTrue (found.elim fun x ok => ⟨.cons true x,ok⟩)
     | .isFalse nt =>
       .isFalse (fun ⟨.cons b x,u⟩ =>
         match b, u with
         | false, v => nf ⟨x,v⟩
         | true, v => nt ⟨x,v⟩)

local instance decExistsWord {n : Nat} (p : W n → Prop) [DecidablePred p] :
    Decidable (∃ x, p x) := search n p
local instance decAllWord {n : Nat} (p : W n → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  if h : ∃ x, ¬p x then
    .isFalse (fun u => h.elim fun x q => q (u x))
  else
    .isTrue (fun x => Decidable.byContradiction (fun q => h ⟨x,q⟩))

/- A forecast may repeat or omit guesses. Fill the slots with distinct guesses by
   replacing duplicate entries one at a time with words outside the image. The
   number of unused words is a strictly decreasing natural-number measure. -/
namespace Padding

abbrev Table := W 4 → W 14

def unused (f : Table) (x : W 14) : Int := by
  exact ind (¬ ∃ i, f i = x)

def remaining (f : Table) : Int := sum 14 (unused f)

theorem remaining_nonneg (f : Table) : 0 ≤ remaining f :=
  sum_nonneg (fun _ => ind_nonneg)

theorem outside (f : Table) : ∃ x, ¬ ∃ i, f i = x := by
  apply Decidable.byContradiction
  intro h
  have le : sum 14 (fun _ => (1:Int)) ≤ sum 14 (fun x => sum 4 (fun i => ind (f i = x))) := by
    refine sum_le ?_
    intro x
    obtain ⟨j,hj⟩ : ∃ i, f i = x := Decidable.byContradiction (fun hx => h ⟨x,hx⟩)
    have v := term_le_sum (f := fun i => ind (f i = x)) (fun _ => ind_nonneg) j
    simpa only [show ind (f j = x) = 1 by simp [ind,hj]] using v
  rw [sum_const, sum_comm] at le
  simp only [sum_delta', sum_const] at le
  exact (by decide : ¬ (2:Int)^14 * 1 ≤ 2^4 * 1) le

theorem improves (f g : Table) (sub : ∀ i, ∃ j, g j = f i)
    (a : W 14) (absent : ¬ ∃ i, f i = a) (present : ∃ j, g j = a) :
    remaining g < remaining f := by
  have h : ∀ x, 0 ≤ unused f x - unused g x := by
    intro x
    by_cases h : ∃ i, f i = x
    · have h' : ∃ j, g j = x := by
        obtain ⟨i,rfl⟩ := h
        exact sub i
      simp [unused,ind,h,h']
    · have u : unused f x = 1 := by simp [unused,ind,h]
      have v : unused g x ≤ 1 := ind_le_one
      omega
  have h₀ := term_le_sum (f := fun x => unused f x - unused g x) h a
  rw [sum_sub] at h₀
  have u : unused f a = 1 := by simp [unused,ind,absent]
  have v : unused g a = 0 := by simp [unused,ind,present]
  unfold remaining
  omega

theorem extend (f : Table) : ∃ g : Table, Function.Injective g ∧ ∀ i, ∃ j, g j = f i := by
  suffices ∀ (n : Nat) (v : Table), remaining v ≤ (n:Int) →
      ∃ g : Table, Function.Injective g ∧ ∀ i, ∃ j, g j = v i by
    exact this (remaining f).toNat f (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv
    by_cases h : ∀ i k, v i = v k → i = k
    · exact ⟨v,fun {_ _} e => h _ _ e,fun i => ⟨i,rfl⟩⟩
    obtain ⟨i,k,hik,ne⟩ : ∃ i k, v i = v k ∧ i ≠ k := by
      apply Decidable.byContradiction
      intro h'
      exact h (fun i k e => Decidable.byContradiction (fun ne => h' ⟨i,k,e,ne⟩))
    obtain ⟨a,ha⟩ := outside v
    let w : Table := fun u => if u = i then a else v u
    have sub : ∀ u, ∃ j, w j = v u := by
      intro u
      by_cases hu : u = i
      · exact ⟨k, by simp [w,Ne.symm ne,hik,hu]⟩
      · exact ⟨u, by simp [w,hu]⟩
    have lt := improves v w sub a ha ⟨i,by simp [w]⟩
    have z := remaining_nonneg w
    obtain ⟨g,hg,hs⟩ := ih (remaining w).toNat (by omega) w (by omega)
    refine ⟨g,hg,?_⟩
    intro u
    obtain ⟨j,hj⟩ := sub u
    exact hj ▸ hs j
end Padding

/- Place a parity coordinate at the front. Every extension has even
   weight. An even distance stays fixed and an odd distance rises by one. -/
def appendParity {n : Nat} (x : W n) : W (n+1) :=
  .cons (decide (wt x % 2 = 1)) x

theorem appendParity_even {n : Nat} (x : W n) : wt (appendParity x) % 2 = 0 := by
  unfold appendParity
  rw [wt]
  by_cases p : wt x % 2 = 1
  · rw [decide_eq_true p]; simp [Bool.toNat]; omega
  · rw [decide_eq_false p]; simp [Bool.toNat]; omega

theorem extendLower (h : ∀ C : Code, EvenCode C → Distinct C → Covers C → False)
    (f : W 4 → W 14) : ∃ x : W 14, ∀ i, 5 ≤ dist x (f i) := by
  apply Decidable.byContradiction
  intro h'
  obtain ⟨g,inj,sub⟩ := Padding.extend f
  let C : Code := fun j => appendParity (g j)
  have he : EvenCode C := fun j => appendParity_even (g j)
  have hd : Distinct C := by
    intro i j e
    apply inj
    exact (W.cons.inj e).2
  refine h C he hd ?_
  intro y hy
  cases y with
  | cons b x =>
    obtain ⟨i,hi⟩ : ∃ i, dist x (f i) ≤ 4 := by
      apply Decidable.byContradiction
      intro v
      refine h' ⟨x,fun i => ?_⟩
      have ne : ¬ dist x (f i) ≤ 4 := fun e => v ⟨i,e⟩
      omega
    obtain ⟨j,hj⟩ := sub i
    refine ⟨j,?_⟩
    have ev := dist_parity (.cons b x) (C j)
    have h₂ := he j
    have bound : dist (.cons b x) (C j) ≤ dist x (f i) + 1 := by
      unfold C
      rw [hj,appendParity,dist]
      split <;> omega
    omega

#print axioms Cube.extendLower
end Cube

