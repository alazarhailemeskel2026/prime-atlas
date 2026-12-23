import ForcedWordScales

/-!
# A sufficiently long internal segment

The prefix and suffix of length ceil(k/2) overlap at their central
position when k is odd. If the prefix crosses a coarse boundary, the
start of the suffix has already crossed it. The span bound leaves
no room for another crossing. Selecting a longest internal segment
is therefore possible without a parity restriction.
-/

set_option autoImplicit false
open Finset ForcedWord
open scoped Classical
noncomputable section
namespace MonitorMerge

variable (c : ForcedWord.Config) {m d k x : ℕ}

theorem internal_side (hd : AtScale m d) (hk : c.Main m k) :
    ∃ i v : ℕ, i+v ≤ k ∧ k ≤ 2*v ∧ c.internal m (x+i*d) d v := by
  let P := 2 ^ c.U m
  let u := (k+1)/2
  let i := k/2
  have hp : 0 < P := by dsimp [P]; positivity
  have hsum : i + u = k := by dsimp [i,u]; omega
  have hlong : k ≤ 2*u := by dsimp [u]; omega
  by_cases he : ∀ j < u, (x + j*d) / P = x / P
  · refine ⟨0,u,by omega,hlong,?_⟩
    simpa only [zero_mul,add_zero] using (c.shared (m := m) he)
  push_neg at he
  obtain ⟨j,hj,hne⟩ := he
  have hji : j ≤ i := by dsimp [u] at hj; dsimp [i]; omega
  have hi : x / P < (x + i*d) / P :=
    (lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_add_right _ _)) (Ne.symm hne)).trans_le
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right d hji) x))
  refine ⟨i,u,hsum.le,hlong,c.shared ?_⟩
  intro z hz
  have hl : (x+i*d)/P ≤ (x+i*d+z*d)/P := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hspan : i*d+z*d ≤ P := by
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right d (show i+z ≤ 2*k by omega)).trans
      (c.span hd (c.main_le_h hk))
  have hb : (x+i*d+z*d)/P ≤ x/P + 1 :=
    (Nat.div_le_div_right (show x+i*d+z*d ≤ x+P by omega)).trans_eq (Nat.add_div_right x hp)
  change (x+i*d+z*d)/P = (x+i*d)/P
  omega

theorem longest_side (hd : AtScale m d) (hk : c.Main m k) :
    ∃ i v : ℕ, i+v ≤ k ∧ k ≤ 2*v ∧ c.internal m (x+i*d) d v ∧
      ∀ j u : ℕ, j+u ≤ k → c.internal m (x+j*d) d u → u ≤ v := by
  let T := (range (k+1)).filter fun u => ∃ j, j+u ≤ k ∧ c.internal m (x+j*d) d u
  obtain ⟨j,u,hk',hu,hi⟩ := internal_side c (x := x) hd hk
  have ha : u ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),j,hk',hi⟩
  have h : T.Nonempty := ⟨u,ha⟩
  obtain ⟨i,hv,hin⟩ := (mem_filter.mp (T.max'_mem h)).2
  exact ⟨i,T.max' h,hv,hu.trans (Nat.mul_le_mul_left _ (T.le_max' u ha)),hin,
    fun j' u' he hc => T.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega),j',he,hc⟩)⟩

#print axioms internal_side
#print axioms longest_side
end MonitorMerge
