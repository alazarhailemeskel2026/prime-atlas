import AuditRules
set_option autoImplicit false
set_option Elab.async false

/-!
# Rigidity for threshold-optimal writers

Any two labeled readers attaining 688 misses with the same writer must
coincide. The proof uses the parity extension and small intersection counts.
-/
namespace Cube.Audit
open Cube.Simplex Cube.SharedCoins Cube.Optimal
namespace Rigid

def Honors (b : W 15 → W 4) (F : Code) : Prop :=
  ∀ y i, wt y % 2 = 0 → dist y (F i) ≤ 4 → dist y (F (b y)) ≤ 4

def liftWriter (a : Writer) : W 15 → W 4
  | .cons _ x => a x

theorem liftHits (a : Writer) (f : Reader) (h : takesHits a f) :
    Honors (liftWriter a) (parityCode f) := by
  intro y i ev near
  cases y with
  | cons k x =>
    have lo : dist x (f i) ≤ 4 := by
      rw [parityCode,appendParity,dist] at near
      omega
    have orig := h x i lo
    have par := dist_parity (.cons k x) (parityCode f (a x))
    have pe := parityCode_even f (a x)
    have hi : dist (.cons k x) (parityCode f (a x)) ≤ dist x (f (a x)) + 1 := by
      rw [parityCode,appendParity,dist]
      split <;> omega
    rw [liftWriter]
    omega

theorem forced (b : W 15 → W 4) (F : Code) (respect : Honors b F)
    (eq : Equidistant F) (y : W 15) (i : W 4) (ev : wt y % 2 = 0)
    (near : dist y (F i) ≤ 2) : b y = i := by
  by_cases same : b y = i
  · exact same
  · have hi := eq (b y) i same
    have lo := respect y i ev (by omega)
    have t := (tripleBounds y (F (b y)) (F i)).2.2.1
    omega

def forbidden (u v w : Nat) := ind (u % 2 = 0 ∧ u ≤ 2 ∧ v ≤ 4 ∧ 4 < w)

private theorem witness : ∀ d : Fin 4, ∀ e : Fin 8, 1 < e.val →
    d.val + e.val ≥ 4 → e.val ≤ d.val + 4 →
    0 < triple forbidden 15 (2*d.val) (2*e.val) 8 := by decide +kernel

theorem separate (b : W 15 → W 4) (F G : Code)
    (ef : EvenCode F) (eg : EvenCode G) (qf : Equidistant F) (qg : Equidistant G)
    (hf : Honors b F) (hg : Honors b G)
    (i j : W 4) (ne : i ≠ j) (away : 2 < dist (F i) (G i)) :
    8 ≤ dist (F i) (G j) := by
  have zero (y : W 15) : forbidden (dist y (F i)) (dist y (G j)) (dist y (G i)) = 0 := by
    unfold forbidden ind
    split
    · next h =>
        have p := dist_parity y (F i)
        have := ef i
        have ev : wt y % 2 = 0 := by omega
        have hi := hg y j ev h.2.2.1
        rw [forced b F hf qf y i ev h.2.1] at hi
        omega
    · rfl
  have z := sum_congr zero
  rw [tripleSum,sum_const,Int.mul_zero,qg j i (Ne.symm ne)] at z
  have p := dist_parity (F i) (G j)
  have q := dist_parity (F i) (G i)
  have := ef i
  have := eg i
  have := eg j
  have := dist_le (F i) (G i)
  have tri := tripleBounds (F i) (G j) (G i)
  rw [qg j i (Ne.symm ne)] at tri
  by_cases h : 8 ≤ dist (F i) (G j)
  · exact h
  · have v := witness ⟨dist (F i) (G j)/2, by omega⟩
        ⟨dist (F i) (G i)/2, by omega⟩ (by simp only; omega)
        (by simp only; omega) (by simp only; omega)
    simp only [show 2*(dist (F i) (G j)/2) = dist (F i) (G j) by omega,
      show 2*(dist (F i) (G i)/2) = dist (F i) (G i) by omega] at v
    omega

theorem short (b : W 15 → W 4) (F G : Code)
    (ef : EvenCode F) (eg : EvenCode G) (qf : Equidistant F) (qg : Equidistant G)
    (hf : Honors b F) (hg : Honors b G)
    (i : W 4) (moved : F i ≠ G i) : dist (F i) (G i) = 2 := by
  have d : dist (F i) (G i) ≠ 0 := fun h => moved ((dist_zero _ _).mp h)
  have p := dist_parity (F i) (G i)
  have := ef i
  have := eg i
  by_cases far : 2 < dist (F i) (G i)
  · have low (j : W 4) : 8 - 6*ind (j=i) ≤ (dist (F i) (G j) : Int) := by
      by_cases e : j=i
      · subst j
        simp only [ind, ↓reduceIte]
        omega
      · have lo := separate b F G ef eg qf qg hf hg i j (Ne.symm e) far
        simp only [ind, if_neg e]
        omega
    have v := sum_le low
    have eq := distances_first G qg (F i)
    rw [sum_sub,sum_const] at eq
    rw [sum_sub,sum_const,mul_sum,sum_delta] at v
    omega
  · omega

#print axioms short

def changed (F G : Code) (j : W 4) := ind (F j ≠ G j)

def coord (F G : Code) (i j : W 4) := (dist (G i) (F j) : Int) - 7

theorem possible (F G : Code) (ef : EvenCode F) (eg : EvenCode G)
    (qf : Equidistant F) (i j : W 4) (step : dist (F i) (G i) = 2)
    (ne : j ≠ i) : dist (G i) (F j) = 6 ∨ dist (G i) (F j) = 8 ∨
      dist (G i) (F j) = 10 := by
  have d := qf i j (Ne.symm ne)
  have h := tripleBounds (F i) (G i) (F j)
  have p := dist_parity (G i) (F j)
  have := eg i
  have := ef j
  omega

theorem eight_changes (F G : Code) (ef : EvenCode F) (eg : EvenCode G)
    (qf : Equidistant F) (qg : Equidistant G) (i : W 4)
    (step : dist (F i) (G i) = 2) : 8 ≤ sum 4 (changed F G) := by
  have bound (j : W 4) :
      coord F G i j * coord F G i j - 2 * coord F G i j + 1 ≤
      32 * ind (j=i) + 4 * changed F G j := by
    by_cases e : j=i
    · subst j
      have moved : F i ≠ G i := fun q => by rw [q,dist_self] at step; omega
      simp only [coord,dist_symm (G i) (F i),step,ind,changed,if_pos moved,↓reduceIte]
      decide
    · by_cases moved : F j ≠ G j
      · rcases possible F G ef eg qf i j step e with h|h|h <;>
          simp only [coord,h,changed,ind,if_neg e,if_pos moved] <;> decide
      · have same : F j = G j := by
          by_cases s : F j = G j
          · exact s
          · exact False.elim (moved s)
        simp only [coord,changed,ind,if_neg e,same,ne_eq,not_true_eq_false,↓reduceIte,qg i j (Ne.symm e)]
        decide
  have t := sum_le bound
  have u : sum 4 (coord F G i) = 8 := distances_first F qf (G i)
  have v : sum 4 (fun j => coord F G i j * coord F G i j) = 64 :=
    distances_second F qf (G i)
  rw [sum_add,sum_sub,mul_sum,sum_const,sum_add,mul_sum,mul_sum,sum_delta] at t
  omega

def lost (u v : Nat) := ind (u % 2 = 0 ∧ u ≤ 4 ∧ 4 < v)
def overlap (u v w : Nat) := lost u v * ball w

private theorem checkLost : inter cap (fun v => 1 - ball v) 15 2 = 715 := by
  decide +kernel

private theorem checkOverlap :
    triple overlap 15 2 0 2 = 715 ∧ triple overlap 15 2 8 6 = 15 ∧
    triple overlap 15 2 8 8 = 35 ∧ triple overlap 15 2 8 10 = 70 := by
  decide +kernel

theorem loss_count (F G : Code)
    (i : W 4) (step : dist (F i) (G i) = 2) :
    sum 15 (fun y => lost (dist y (F i)) (dist y (G i))) = 715 := by
  have eq (y : W 15) :
      lost (dist y (F i)) (dist y (G i)) = cap (dist y (F i)) * (1 - ball (dist y (G i))) := by
    by_cases v : dist y (G i) ≤ 4
    · have z := Nat.not_lt_of_ge v
      simp [lost,cap,ball,ind,v,z]
    · have z := Nat.lt_of_not_ge v
      simp [lost,cap,ball,ind,v,z]
  rw [sum_congr eq,sum_inter cap (fun v => 1 - ball v),step]
  exact checkLost

theorem overlap_count (F G : Code) (ef : EvenCode F) (eg : EvenCode G)
    (qf : Equidistant F) (i : W 4) (step : dist (F i) (G i) = 2) :
    sum 4 (fun j => sum 15 (fun y =>
      overlap (dist y (F i)) (dist y (G i)) (dist y (F j)))) = 1265 := by
  obtain ⟨a,b,c,d⟩ := checkOverlap
  have entry (j : W 4) :
      8 * sum 15 (fun y => overlap (dist y (F i)) (dist y (G i)) (dist y (F j))) =
      15 * (coord F G i j * coord F G i j) + 80 * coord F G i j + 185 + 5560*ind (j=i) := by
    rw [tripleSum,step]
    by_cases e : j=i
    · subst j
      simp only [coord,dist_self,dist_symm (G i) (F i),step,a,ind,↓reduceIte]
      decide
    · rw [qf i j (Ne.symm e)]
      rcases possible F G ef eg qf i j step e with h|h|h <;>
        simp only [coord,h,b,c,d,ind,if_neg e] <;> decide
  have t := sum_congr entry
  have u : sum 4 (coord F G i) = 8 := distances_first F qf (G i)
  have v : sum 4 (fun j => coord F G i j * coord F G i j) = 64 :=
    distances_second F qf (G i)
  rw [mul_sum,sum_add,sum_add,sum_add,mul_sum,mul_sum,sum_const,mul_sum,sum_delta] at t
  omega

#print axioms eight_changes
#print axioms overlap_count

def burden (b : W 15 → W 4) (G : Code) (i : W 4) (y : W 15) : Int :=
  ind (b y = i) * hole G y

theorem burden_nonneg (b : W 15 → W 4) (G : Code) (i : W 4) (y : W 15) :
    0 ≤ burden b G i y := Int.mul_nonneg ind_nonneg ind_nonneg

theorem hit_or_hole (b : W 15 → W 4) (G : Code) (hg : Honors b G)
    (y : W 15) (ev : wt y % 2 = 0) (miss : 4 < dist y (G (b y))) : hole G y = 1 := by
  have z (j : W 4) : ball (dist y (G j)) = 0 := by
    have n : ¬dist y (G j) ≤ 4 := fun h => Nat.not_le_of_lt miss (hg y j ev h)
    rw [ball,ind,if_neg n]
  have m : mass G y = 0 := by rw [mass,sum_congr z,sum_const,Int.mul_zero]
  rw [hole,ind,if_pos ⟨ev,m⟩]

theorem charge (b : W 15 → W 4) (F G : Code) (ef : EvenCode F)
    (hf : Honors b F) (hg : Honors b G) (i : W 4) (y : W 15) :
    2 * lost (dist y (F i)) (dist y (G i)) ≤
      burden b G i y + sum 4 (fun j => overlap (dist y (F i)) (dist y (G i)) (dist y (F j))) := by
  have non := burden_nonneg b G i y
  by_cases h : dist y (F i) % 2 = 0 ∧ dist y (F i) ≤ 4 ∧ 4 < dist y (G i)
  · have p := dist_parity y (F i)
    have := ef i
    have ev : wt y % 2 = 0 := by omega
    have covered := hf y i ev h.2.1
    simp only [overlap,lost,ind,if_pos h,Int.one_mul,Int.mul_one]
    by_cases same : b y = i
    · have miss := h.2.2
      rw [← same] at miss
      have one : burden b G i y = 1 := by
        rw [burden,ind,if_pos same,hit_or_hole b G hg y ev miss,Int.one_mul]
      have lo := term_le_sum (f := fun j => ball (dist y (F j))) (fun _ => ind_nonneg) i
      have ini : ball (dist y (F i)) = 1 := by rw [ball,ind,if_pos h.2.1]
      omega
    · have lo (j : W 4) :
          ind (j=i) + ind (j=b y) ≤ ball (dist y (F j)) := by
        by_cases ji : j=i
        · subst j
          simp [ind,ball,h.2.1, Ne.symm same]
        · by_cases jb : j = b y
          · subst j
            simp [ind,ball,covered,same]
          · rw [ind,ind,if_neg ji,if_neg jb,Int.zero_add]
            exact ind_nonneg
      have q := sum_le lo
      rw [sum_add,sum_delta,sum_delta] at q
      omega
  · simp only [overlap,lost,ind,if_neg h,Int.zero_mul,Int.mul_zero,sum_const,Int.add_zero]
    exact non

theorem burden_bound (b : W 15 → W 4) (F G : Code)
    (ef : EvenCode F) (eg : EvenCode G) (qf : Equidistant F) (qg : Equidistant G)
    (hf : Honors b F) (hg : Honors b G) (i : W 4) :
    165 * changed F G i ≤ sum 15 (burden b G i) := by
  by_cases moved : F i ≠ G i
  · have step := short b F G ef eg qf qg hf hg i moved
    have lo := sum_le (charge b F G ef hf hg i)
    rw [mul_sum,sum_add,sum_comm,loss_count F G i step,
      overlap_count F G ef eg qf i step] at lo
    rw [changed,ind,if_pos moved]
    omega
  · rw [changed,ind,if_neg moved,Int.mul_zero]
    exact sum_nonneg (burden_nonneg b G i)

theorem same (b : W 15 → W 4) (F G : Code)
    (ef : EvenCode F) (eg : EvenCode G) (qf : Equidistant F) (qg : Equidistant G)
    (hf : Honors b F) (hg : Honors b G) (num : holes G = 688) : F = G := by
  have low := sum_le (burden_bound b F G ef eg qf qg hf hg)
  have total : sum 4 (fun i => sum 15 (burden b G i)) = 688 := by
    rw [sum_comm]
    simp only [burden,sum_mul,sum_delta',Int.one_mul]
    exact num
  rw [mul_sum,total] at low
  funext i
  by_cases eq : F i = G i
  · exact eq
  · have many := eight_changes F G ef eg qf qg i (short b F G ef eg qf qg hf hg i eq)
    omega

#print axioms loss_count
#print axioms hit_or_hole
#print axioms charge
#print axioms burden_bound
#print axioms same
end Rigid

theorem threshold_unique (a : Writer) (f g : Reader)
    (ef : sum 14 (failure a f) = 688)
    (eg : sum 14 (failure a g) = 688) : f = g := by
  obtain ⟨sf,hf⟩ := (misses_iff a f).mp ef
  obtain ⟨sg,hg⟩ := (misses_iff a g).mp eg
  have fg := Rigid.same (Rigid.liftWriter a) (parityCode f) (parityCode g)
    (parityCode_even f) (parityCode_even g)
    ((equality14 f).mp ((characterize14 f).mpr sf))
    ((equality14 g).mp ((characterize14 g).mpr sg))
    (Rigid.liftHits a f hf) (Rigid.liftHits a g hg)
    ((holes_parity g).trans ((characterize14 g).mpr sg))
  funext i
  exact (W.cons.inj (congrFun fg i)).2

theorem threshold_private {I J : Type} (a : I → Writer) (b : J → Reader)
    (active : ∀ i j, sum 14 (failure (a i) (b j)) = 688) (i₀ : I) (j₀ : J) :
    (∀ j, b j = b j₀) ∧
    (∀ i j x, failure (a i) (b j) x = failure (a i₀) (b j₀) x) := by
  have unique := fun j => threshold_unique (a i₀) (b j) (b j₀) (active i₀ j) (active i₀ j₀)
  refine ⟨unique, ?_⟩
  intro i j x
  rw [unique j]
  have hi := ((misses_iff _ _).mp (active i j₀)).2 x (a i₀ x)
  have h0 := ((misses_iff _ _).mp (active i₀ j₀)).2 x (a i x)
  by_cases same : dist x (b j₀ (a i₀ x)) ≤ 4
  · have m := hi same
    have lo : ¬5 ≤ dist x (b j₀ (a i₀ x)) := by omega
    have li : ¬5 ≤ dist x (b j₀ (a i x)) := by omega
    simp [SharedCoins.failure,ind,li,lo]
  · have v : ¬dist x (b j₀ (a i x)) ≤ 4 := fun h => same (h0 h)
    have lo : 5 ≤ dist x (b j₀ (a i₀ x)) := by omega
    have li : 5 ≤ dist x (b j₀ (a i x)) := by omega
    simp [SharedCoins.failure,ind,li,lo]

#print axioms threshold_unique
#print axioms threshold_private
end Cube.Audit
