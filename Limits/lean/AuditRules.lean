import Minimax
import ExtendList
set_option autoImplicit false

/-!
# An exact statement for the actions of the sender, and an ordinary list bound
A reader need not have distinct outputs. An arbitrary writer may choose
anything it likes. The two optimality criteria require different writer rules.
-/
namespace Cube.Audit
open Cube.Simplex Cube.SharedCoins Cube.Optimal

def spaced (f : Reader) :=
  ∀ i j, i ≠ j → dist (f i) (f j) = 7 ∨ dist (f i) (f j) = 8

def choosesNearest (a : Writer) (f : Reader) :=
  ∀ x i, dist x (f (a x)) ≤ dist x (f i)

def takesHits (a : Writer) (f : Reader) :=
  ∀ x i, dist x (f i) ≤ 4 → dist x (f (a x)) ≤ 4

theorem sum_tight {n : Nat} {p q : W n → Int} (h : ∀ x, p x ≤ q x) :
    sum n p = sum n q ↔ ∀ x, p x = q x := by
  constructor
  · intro e x
    have v := term_le_sum (f := fun y => q y - p y) (fun y => by change 0 ≤ q y - p y; have := h y; omega) x
    rw [sum_sub, e] at v
    have := h x
    omega
  · exact sum_congr

theorem error_floor (a : Writer) (f : Reader) :
    56768 ≤ sum 14 (mistakes a f) := by
  exact Int.le_trans (best_pair f).2.1
    (sum_le (fun x => Int.ofNat_le.mpr (nearest_le f x (a x))))

theorem miss_floor (a : Writer) (f : Reader) :
    688 ≤ sum 14 (failure a f) :=
  Int.le_trans (lower14 f) (deterministicLower a f)

theorem mean_iff (a : Writer) (f : Reader) :
    sum 14 (mistakes a f) = 56768 ↔ spaced f ∧ choosesNearest a f := by
  have le (x : W 14) : (nearest f x : Int) ≤ mistakes a f x :=
    Int.ofNat_le.mpr (nearest_le f x (a x))
  have tight : totalError f = sum 14 (mistakes a f) ↔ choosesNearest a f := by
    rw [totalError, sum_tight le]
    constructor
    · intro h x i
      have m := h x
      unfold mistakes at m
      have := nearest_le f x i
      omega
    · intro h x
      obtain ⟨i,e⟩ := nearest_hit f x
      have := h x i
      have := nearest_le f x (a x)
      unfold mistakes
      omega
  have tab : totalError f = 56768 ↔ spaced f :=
    (best_pair f).2.2.1.symm.trans (characterize14 f)
  constructor
  · intro e
    have l : totalError f ≤ sum 14 (mistakes a f) := sum_le le
    have u := (best_pair f).2.1
    exact ⟨tab.mp (by omega),tight.mp (by omega)⟩
  · rintro ⟨s,h⟩
    exact (tight.mpr h).symm.trans (tab.mpr s)

theorem misses_iff (a : Writer) (f : Reader) :
    sum 14 (failure a f) = 688 ↔ spaced f ∧ takesHits a f := by
  have hmin (x : W 14) : ind (5 ≤ nearest f x) ≤ failure a f x := by
    have := nearest_le f x (a x)
    by_cases b : 5 ≤ nearest f x
    · have c : 5 ≤ dist x (f (a x)) := by omega
      simp only [SharedCoins.failure, ind, if_pos b, if_pos c, Int.le_refl]
    · rw [ind,if_neg b]
      exact ind_nonneg
  have tight : holes14 f = sum 14 (failure a f) ↔ takesHits a f := by
    rw [← nearest_holes, sum_tight hmin]
    constructor
    · intro h x i hi
      have e := h x
      have := nearest_le f x i
      have b : ¬5 ≤ nearest f x := by omega
      rw [ind,if_neg b] at e
      by_cases c : 5 ≤ dist x (f (a x))
      · rw [SharedCoins.failure,ind,if_pos c] at e
        omega
      · omega
    · intro h x
      obtain ⟨i,e⟩ := nearest_hit f x
      have := nearest_le f x (a x)
      by_cases b : 5 ≤ nearest f x
      · have c : 5 ≤ dist x (f (a x)) := by omega
        rw [ind,if_pos b,SharedCoins.failure,ind,if_pos c]
      · have u := h x i (by omega)
        have c : ¬5 ≤ dist x (f (a x)) := by omega
        rw [ind,if_neg b,SharedCoins.failure,ind,if_neg c]
  constructor
  · intro e
    have := deterministicLower a f
    have := lower14 f
    exact ⟨(characterize14 f).mp (by omega),tight.mp (by omega)⟩
  · rintro ⟨s,h⟩
    exact (tight.mpr h).symm.trans ((characterize14 f).mpr s)

theorem mean_implies_misses (a : Writer) (f : Reader)
    (optimal : sum 14 (mistakes a f) = 56768) : sum 14 (failure a f) = 688 := by
  obtain ⟨s,h⟩ := (mean_iff a f).mp optimal
  exact (misses_iff a f).mpr ⟨s, fun x i b => Nat.le_trans (h x i) b⟩

def listMisses (L : List (W 14)) :=
  sum 14 (fun x => ind (∀ y ∈ L, 5 ≤ dist x y))

private def listed (L : List (W 14)) (i : W 4) : W 14 :=
  (L[binaryValue i]?).getD (L.headD (repeatBit false 14))

private theorem list_aux (L : List (W 14)) (h : L.length ≤ 16) :
    holes14 (listed L) ≤ listMisses L := by
  rw [← nearest_holes]
  refine sum_le (fun x => ?_)
  by_cases u : 5 ≤ nearest (listed L) x
  · have v : ∀ y ∈ L, 5 ≤ dist x y := by
      intro y hy
      obtain ⟨i,hi,hiy⟩ := List.mem_iff_getElem.mp hy
      obtain ⟨w,hw⟩ := binaryValue_surjective (n:=4) (i:=i) (by omega)
      have e : listed L w = y := by simp [listed,hw,hi,hiy]
      have := nearest_le (listed L) x w
      rw [e] at this
      omega
    rw [ind,if_pos u,ind,if_pos v]; decide
  · rw [ind,if_neg u]
    exact ind_nonneg

theorem list_bound (L : List (W 14)) (h : L.length ≤ 16) : 688 ≤ listMisses L :=
  Int.le_trans (lower14 (listed L)) (list_aux L h)

theorem shorter_bound (L : List (W 14)) (h : L.length ≤ 15) : 756 ≤ listMisses L := by
  obtain ⟨i,hi⟩ := binaryValue_surjective (n:=4) (i:=0) (by decide)
  obtain ⟨j,hj⟩ := binaryValue_surjective (n:=4) (i:=15) (by decide)
  have ne : i ≠ j := by intro e; rw [e] at hi; omega
  have e : listed L i = listed L j := by
    unfold listed
    rw [hi,hj,List.getElem?_eq_none h]
    cases L <;> rfl
  exact Int.le_trans (repeatBound lower14 (listed L) i j e ne) (list_aux L (by omega))

#print axioms error_floor
#print axioms miss_floor
#print axioms mean_iff
#print axioms misses_iff
#print axioms mean_implies_misses
#print axioms list_bound
#print axioms shorter_bound
end Cube.Audit
