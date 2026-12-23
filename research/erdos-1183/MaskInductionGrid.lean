import MaskInductionWeights

/-!
# The finite grid of test intervals

Intervals have integer origins and natural lengths. In the long case
we group levels by the rank of their common ideal, in bins of half
the test length. The active mass is at most half a test length. Thus
the same window covers the full range of every level in a bin.
The final windows slide left if needed to stay in the parent. There
are at most six at any point. For short parents a single window
suffices, with possible padding on the right.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace MaskInduction

structure Grid where
  base : Window
  limit : ℕ
  pad : ℕ
  large : 2 ≤ limit
  positive : 0 < base.n

namespace Grid

variable (G : Grid)

def step := G.limit / 2
def length := if G.base.n ≤ G.limit then max G.base.n G.pad else G.limit
def key (z : ℕ) := if G.base.n ≤ G.limit then 0 else z / G.step
def start (j : ℕ) := if G.base.n ≤ G.limit then 0 else min (j * G.step) (G.base.n - G.limit)
def test (j : ℕ) : Window := ⟨G.base.l + G.start j, G.length⟩
def used (S : Finset ℕ) : Prop := ∀ j ∈ S, ∃ z < G.base.n, G.key z = j

theorem step_pos : 0 < G.step := by
  have := G.large
  unfold step
  omega

theorem length_pos : 0 < G.length := by
  have := G.positive
  have h := G.large
  unfold length
  split <;> omega

theorem length_le (hp : G.pad ≤ G.limit) : G.length ≤ G.limit := by
  unfold length
  split <;> omega

theorem length_ge {k : ℕ} (hk : k ≤ G.limit) (hr : k ≤ max G.base.n G.pad) :
    k ≤ G.length := by
  unfold length
  split <;> assumption

theorem range_mem {z y : ℕ} (hy : y < G.base.n) (hl : z ≤ y) (hu : y ≤ z + G.step) :
    G.base.l + (y : ℤ) ∈ (G.test (G.key z)).points := by
  rw [Window.mem_points]
  unfold test
  dsimp only
  by_cases h : G.base.n ≤ G.limit
  · simp only [start, length, if_pos h]
    omega
  simp only [start, length, key, if_neg h]
  have h₁ := Nat.div_mul_le_self z G.step
  have h₂ := Nat.mod_lt z G.step_pos
  have h₃ := Nat.mod_add_div z G.step
  rw [mul_comm G.step] at h₃
  have h₄ : 2 * G.step ≤ G.limit := by unfold step; omega
  omega

theorem test_inside (hp : G.pad ≤ G.base.n) (j : ℕ) :
    (G.test j).points ⊆ G.base.points := by
  intro x hx
  simp only [Window.mem_points, test, start, length] at hx ⊢
  split at hx <;> omega

theorem test_extended (j : ℕ) :
    (G.test j).points ⊆ (Window.mk G.base.l (G.base.n+G.pad)).points := by
  intro x hx
  simp only [Window.mem_points, test, start, length] at hx ⊢
  split at hx <;> omega

variable {G} {S : Finset ℕ}

theorem used.short (h : G.used S) (hshort : G.base.n ≤ G.limit) :
    S ⊆ {0} := by
  intro j hj
  obtain ⟨z,_,rfl⟩ := h j hj
  simp [key,hshort]

/-- Even the last few bins whose windows end at the same site count
    separately in this overlap estimate. -/
theorem used.overlap (h : G.used S) (x : ℤ) :
    (S.filter fun j => x ∈ (G.test j).points).card ≤ 6 := by
  let T := S.filter fun j => x ∈ (G.test j).points
  by_cases hs : G.base.n ≤ G.limit
  · have h₀ := card_le_card ((filter_subset (fun j => x ∈ (G.test j).points) S).trans
      (h.short hs))
    exact h₀.trans (by simp)
  rcases T.eq_empty_or_nonempty with he | he
  · exact (card_eq_zero.mpr he).le.trans (Nat.zero_le _)
  let i := T.min' he
  have hin := (mem_filter.mp (T.min'_mem he)).2
  change x ∈ (G.test i).points at hin
  simp only [test, Window.mem_points, start, length, if_neg hs] at hin
  have sub : T ⊆ Ico i (i+6) := by
    intro j hj
    refine mem_Ico.mpr ⟨T.min'_le j hj, ?_⟩
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    simp only [test, Window.mem_points, start, length, if_neg hs] at hx
    obtain ⟨z,hz,he⟩ := h j hj
    simp only [key,if_neg hs] at he
    have hlow : j*G.step ≤ z := by rw [← he]; exact Nat.div_mul_le_self _ _
    have h₁ : 2 * G.limit ≤ 6 * G.step := by
      have := G.large
      unfold step
      omega
    by_contra! hle
    have hm := Nat.mul_le_mul_right G.step hle
    rw [Nat.add_mul] at hm
    omega
  refine (card_le_card sub).trans ?_
  rw [Nat.card_Ico]
  omega

theorem used.cover (h : G.used S) (hp : G.pad ≤ G.base.n) {C : ℝ} (hc : 6 ≤ C) :
    Cover S G.test G.base C :=
  ⟨fun j _ => G.test_inside hp j,
    fun x => (show ((S.filter fun j => x ∈ (G.test j).points).card : ℝ) ≤ 6 by
      exact_mod_cast h.overlap x).trans hc⟩

theorem used.total (h : G.used S) :
    (∑ j ∈ S, (G.test j).n) ≤ 6 * (G.base.n+G.pad) := by
  have hc : Cover S G.test ⟨G.base.l,G.base.n+G.pad⟩ 6 :=
    ⟨fun j _ => G.test_extended j, fun x => by exact_mod_cast h.overlap x⟩
  have h₁ := hc.weight (g := fun _ => (1:ℝ)) (fun _ => le_rfl)
  simp only [Window.weight, sum_const, nsmul_eq_mul, mul_one, Window.card_points] at h₁
  exact_mod_cast h₁

end Grid
#print axioms Grid.range_mem
#print axioms Grid.used.overlap
#print axioms Grid.used.cover
#print axioms Grid.used.total
end MaskInduction
