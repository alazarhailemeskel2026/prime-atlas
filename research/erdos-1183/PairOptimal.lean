import PairLimit

/-!
# Attaining the endpoint-normalized paired rate on every prefix

The supremum of the finite tests is attained as a uniform bound
by one infinite word. An obstruction at bounded length, however
small its real excess, would give a strictly better rational prefix
test. There are only finitely many candidate lengths.
-/

set_option autoImplicit false
noncomputable section
open Finset LinearWord
open scoped Classical
namespace Erdos1183.Pair

def Fits (w : Word) (s : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ s → (score (rank w n):ℝ) ≤ η*n+1

theorem Fits.shorten {s t : ℕ} {w : Word} (h : Fits w s) (ht : t ≤ s) :
    Fits w t := fun n hn hnt => h n hn (hnt.trans ht)

theorem fit (hb : Bounded) (s : ℕ) : ∃ w : Word, Fits w s := by
  by_contra h
  have bad (w : Word) : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧ η*n+1 < (score (rank w n):ℝ) := by
    by_contra hn
    exact h ⟨w,fun n hp ht => le_of_not_gt (fun e => hn ⟨n,hp,ht,e⟩)⟩
  obtain ⟨n₀,hp₀,h₀,_⟩ := bad (fun _ => false)
  let x (n : ℕ) := ⌊η*(n:ℝ)⌋₊ + 1
  obtain ⟨y,hy,hmin⟩ := exists_min_image (Icc 1 s) (fun n => (x n:ℝ) / n)
    ⟨n₀,mem_Icc.mpr ⟨hp₀,h₀⟩⟩
  have hy' : 0 < y := (mem_Icc.mp hy).1
  have ht : η < (x y:ℝ) / y := by
    apply (lt_div_iff₀ (by positivity : (0:ℝ) < y)).mpr
    dsimp only [x]
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have htest : PrefixBound s (x y) y := by
    refine prefix_of_scores ?_
    intro w
    obtain ⟨n,hn,hns,hb'⟩ := bad w
    have h₁ : x y * n ≤ x n * y := by
      have hd := hmin n (mem_Icc.mpr ⟨hn,hns⟩)
      have := (div_le_div_iff₀ (by positivity : (0:ℝ) < y)
        (by positivity : (0:ℝ) < n)).mp hd
      exact_mod_cast this
    have hη := zero_le_one.trans (one_le hb)
    have h₂ : x n + 1 ≤ score (rank w n) := by
      have hf := Nat.floor_le (show 0 ≤ η*(n:ℝ) by positivity)
      have hh : (⌊η*(n:ℝ)⌋₊:ℝ)+1 < score (rank w n) := by linarith only [hf,hb']
      have hnat : ⌊η*(n:ℝ)⌋₊+1 < score (rank w n) := by exact_mod_cast hh
      exact hnat
    refine ⟨n,hn,hns,(Nat.add_le_add_right h₁ y).trans ?_⟩
    rw [← Nat.succ_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left y h₂
  exact ht.not_ge (le_csSup (bdd hb) (show (x y:ℝ)/y ∈ rates from
    ⟨s,x y,y,hy',htest,rfl⟩))

private def Admits (w : Word) (d : ℕ) : Prop :=
  ∀ s : ℕ, ∃ u : Word, (∀ i < d, w i = u i) ∧ Fits u s

/-- At least one of the two next colors preserves viability. -/
private theorem viable_step {d : ℕ} {w : Word} (h : Admits w d) :
    ∃ b : Bool, Admits (Function.update w d b) (d+1) := by
  by_contra hn
  have hb (b : Bool) : ¬Admits (Function.update w d b) (d+1) :=
    fun he => hn ⟨b, he⟩
  obtain ⟨s, hs⟩ := not_forall.mp (hb false)
  obtain ⟨t, ht⟩ := not_forall.mp (hb true)
  obtain ⟨v, hv, hg⟩ := h (max s t)
  have agree : ∀ i < d+1, Function.update w d (v d) i = v i := by
    intro i hi
    by_cases hid : i = d
    · subst i
      simp
    · rw [Function.update_of_ne hid]
      exact hv _ (by omega)
  cases he : v d with
  | false =>
    rw [he] at agree
    exact hs ⟨v, agree, hg.shorten (le_max_left _ _)⟩
  | true =>
    rw [he] at agree
    exact ht ⟨v, agree, hg.shorten (le_max_right _ _)⟩

/-- Build nested viable prefixes and read the color at each coordinate
from the first prefix in which that coordinate has been fixed. -/
theorem optimal_word (hb : Bounded) :
    ∃ w : Word, ∀ n : ℕ, 0 < n → (score (rank w n):ℝ) ≤ η*n+1 := by
  have root : Admits (fun _ => false) 0 := by
    intro s
    obtain ⟨w, hw⟩ := fit hb s
    exact ⟨w, fun i hi => by omega, hw⟩
  let Node := fun d => {v : Word // Admits v d}
  have next (d : ℕ) (v : Node d) :
      ∃ b : Bool, Admits (Function.update v.val d b) (d+1) :=
    viable_step v.property
  choose color hc using next
  let path : ∀ d : ℕ, Node d :=
    Nat.rec (motive := Node) ⟨_, root⟩
      (fun d v => ⟨Function.update v.val d (color d v), hc d v⟩)
  have step (d i : ℕ) (hi : i < d) : (path (d+1)).val i = (path d).val i := by
    change Function.update (path d).val d (color d (path d)) i = _
    exact Function.update_of_ne hi.ne _ _
  let w : Word := fun i => (path (i+1)).val i
  have agree (d : ℕ) : ∀ i < d, w i = (path d).val i := by
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi
      by_cases hid : i = d
      · subst i
        rfl
      · have hi' : i < d := by omega
        exact (ih i hi').trans (step d i hi').symm
  refine ⟨w,?_⟩
  intro n hn
  obtain ⟨u,hu,hg⟩ := (path (n+1)).property n
  have he : score (rank w n) = score (rank u n) :=
    H_agree (k:=n+1) (u:=w) (v:=u) (fun i hi =>
      (agree (n+1) i hi).trans (hu i hi))
  rw [he]
  exact hg n hn le_rfl

#print axioms fit
#print axioms optimal_word
end Erdos1183.Pair
