import PilotTransferDeviation

/-!
# Integer masks and their translated interval weights

We work with the conditional sign experiments of PilotTransfer. A mask
containing zero can be used on a window when every translated copy lies
in the experiment. Costs are summed over all original shifts. New shifts
are added by the same maskSum used for simultaneous deviation tests.

This module proves the two lower bounds for mask growth directly on the
integer line, and the precise projection and length conditions needed
for induction on a moving window.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction

/-- A progression with positive step and k terms. -/
def Run (T : Finset ℤ) (k : ℕ) (a : ℤ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ j : ℕ, j < k → a + (j : ℤ) * d ∈ T

def HasRun (T : Finset ℤ) (k : ℕ) := ∃ a d, Run T k a d

variable {T U D : Finset ℤ} {k d : ℕ} {a : ℤ}

theorem Run.first (h : Run T k a d) (hk : 0 < k) : a ∈ T := by
  simpa using h.2 0 hk

theorem Run.card (h : Run T k a d) : k ≤ T.card := by
  apply le_card_of_inj_on_range (fun j => a + (j : ℤ) * d) h.2
  intro i _ j _ he
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast h.1.ne'
  exact_mod_cast mul_right_cancel₀ hd (add_left_cancel he)

theorem Run.subset (h : Run T k a d) (hs : T ⊆ U) : Run U k a d :=
  ⟨h.1, fun j hj => hs (h.2 j hj)⟩

theorem zero_sum (ht : 0 ∈ T) (hu : 0 ∈ U) : 0 ∈ maskSum T U :=
  mem_maskSum.mpr ⟨0, ht, 0, hu, zero_add _⟩

theorem subset_sum (ht : 0 ∈ T) (U : Finset ℤ) : U ⊆ maskSum T U :=
  fun u hu => mem_maskSum.mpr ⟨0, ht, u, hu, zero_add _⟩

theorem left_subset_sum (T : Finset ℤ) (hu : 0 ∈ U) : T ⊆ maskSum T U :=
  fun t ht => mem_maskSum.mpr ⟨t, ht, 0, hu, add_zero _⟩

/-- Follow the bottom row and then the right column of the addition table. -/
theorem sum_lower (ht : T.Nonempty) (hu : U.Nonempty) :
    T.card + U.card ≤ (maskSum T U).card + 1 := by
  let x := T.max' ht
  let y := U.min' hu
  have hx : x ∈ T := max'_mem T ht
  have hy : y ∈ U := min'_mem U hu
  let L := T.image (fun t => t + y)
  let R := (U.erase y).image (fun u => x + u)
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    intro z hl hr
    obtain ⟨t, ht', rfl⟩ := mem_image.mp hl
    obtain ⟨u, hu', he⟩ := mem_image.mp hr
    obtain ⟨hne, hmu⟩ := mem_erase.mp hu'
    have htx : t ≤ x := le_max' _ _ ht'
    have hyu : y ≤ u := min'_le _ _ hmu
    omega
  have hs : L ∪ R ⊆ maskSum T U := by
    intro z hz
    rcases mem_union.mp hz with hl | hr
    · obtain ⟨t, ht', rfl⟩ := mem_image.mp hl
      exact mem_maskSum.mpr ⟨t, ht', y, hy, rfl⟩
    · obtain ⟨u, hu', rfl⟩ := mem_image.mp hr
      exact mem_maskSum.mpr ⟨x, hx, u, (mem_erase.mp hu').2, rfl⟩
  have hc := card_le_card hs
  have hl : L.card = T.card := card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hr : R.card = (U.erase y).card := card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  rw [card_union_of_disjoint hd, hl, hr] at hc
  have := card_erase_add_one hy
  omega

/-- Follow each start until the first missing term. The exit and its
    index determine the start, so a single exit accounts for at most k starts. -/
theorem run_growth (hn : ¬ HasRun T k) (hd : 0 < d)
    (hu : 0 ∈ U) (hdu : (d : ℤ) ∈ U) :
    T.card ≤ ((maskSum T U).card - T.card) * k := by
  let F := (maskSum T U \ T) ×ˢ range k
  let back := fun p : ℤ × ℕ => p.1 - (p.2 : ℤ) * d
  have hs : T ⊆ F.image back := by
    intro t ht
    have hex : ∃ i : ℕ, i < k ∧ t + (i : ℤ) * d ∉ T := by
      by_contra! h
      exact hn ⟨t, d, hd, h⟩
    let i := Nat.find hex
    obtain ⟨hi, hout⟩ := Nat.find_spec hex
    change i < k at hi
    change t + (i : ℤ) * d ∉ T at hout
    have hip : 0 < i := by
      by_contra hi'
      have h0 : i = 0 := by omega
      simp [h0, ht] at hout
    have hin : t + ((i-1 : ℕ) : ℤ) * d ∈ T := by
      by_contra h
      exact Nat.find_min hex (show i-1 < Nat.find hex from Nat.sub_lt hip (by decide)) ⟨by omega, h⟩
    have hw : t + (i : ℤ) * d ∈ maskSum T U := by
      refine mem_maskSum.mpr ⟨_, hin, _, hdu, ?_⟩
      rw [Int.natCast_sub (by omega : 1 ≤ i)]
      push_cast
      ring
    exact mem_image.mpr ⟨(t + (i : ℤ) * d, i),
      mem_product.mpr ⟨mem_sdiff.mpr ⟨hw, hout⟩, mem_range.mpr hi⟩, add_sub_cancel_right _ _⟩
  have hc := (card_le_card hs).trans card_image_le
  simpa only [F, card_product, card_range, card_sdiff_of_subset (left_subset_sum T hu)] using hc

/-- Finite intervals [l,l+n), with integer endpoints and natural lengths. -/
structure Window where
  l : ℤ
  n : ℕ

namespace Window

def points (I : Window) := sites I.l I.n

def move (I : Window) (a : ℤ) : Window := ⟨I.l + a, I.n⟩

def valid (I : Window) (D T : Finset ℤ) : Prop :=
  0 ∈ T ∧ 0 < I.n ∧ maskSites T I.l I.n ⊆ D

def weight (I : Window) (g : ℤ → ℝ) : ℝ := ∑ x ∈ I.points, g x

def total (I : Window) (g : ℤ → ℝ) (T : Finset ℤ) : ℝ :=
  ∑ a ∈ T, (I.move a).weight g

def mean (I : Window) (P : Profile) (T : Finset ℤ) (b : Bool) : ℝ :=
  maskMean P T I.l I.n b

variable {I J : Window} {x : ℤ} {g : ℤ → ℝ}

@[simp] theorem card_points (I : Window) : I.points.card = I.n := sites_card _ _
@[simp] theorem move_zero (I : Window) : I.move 0 = I := by simp [move]
@[simp] theorem move_move (I : Window) (x y : ℤ) :
    (I.move x).move y = I.move (x+y) := by simp [move, add_assoc]

theorem mem_points : x ∈ I.points ↔ I.l ≤ x ∧ x < I.l + I.n := mem_sites

theorem mem_move : x ∈ (I.move a).points ↔ x - a ∈ I.points := by
  simp only [move, mem_points]
  omega

theorem move_subset (h : J.points ⊆ I.points) (a : ℤ) :
    (J.move a).points ⊆ (I.move a).points :=
  fun _ hx => mem_move.mpr (h (mem_move.mp hx))

theorem proper (hj : 0 < J.n) (ha : 0 < a) (h₀ : J.points ⊆ I.points)
    (h₁ : (J.move a).points ⊆ I.points) : J.n < I.n := by
  have hl := (mem_points.mp (h₀ (mem_points.mpr
    (show J.l ≤ J.l ∧ J.l < J.l + J.n by omega)))).1
  have hx : J.l + a + J.n - 1 ∈ (J.move a).points := by
    rw [mem_points, move]
    simp only
    omega
  have hu := (mem_points.mp (h₁ hx)).2
  omega

theorem project (hi : I.valid D T) (hu : 0 ∈ U)
    (hproj : ∀ e ∈ U, (J.move e).points ⊆ I.points)
    {L : Window} (hl : 0 < L.n) (hs : L.points ⊆ J.points) :
    L.valid D (maskSum T U) := by
  refine ⟨zero_sum hi.1 hu, hl, ?_⟩
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
  obtain ⟨a, ha, e, he, rfl⟩ := mem_maskSum.mp ht
  have hmov : x ∈ (L.move (a+e)).points := hxt
  rw [add_comm, ← move_move] at hmov
  have hy := move_subset ((move_subset hs e).trans (hproj e he)) a hmov
  exact hi.2.2 (mem_biUnion.mpr ⟨a, ha, hy⟩)

theorem weight_nonneg (hg : ∀ x, 1 ≤ g x) (I : Window) : 0 ≤ I.weight g :=
  sum_nonneg fun x _ => zero_le_one.trans (hg x)

theorem total_nonneg (hg : ∀ x, 1 ≤ g x) (I : Window) (T : Finset ℤ) : 0 ≤ I.total g T :=
  sum_nonneg fun _ _ => weight_nonneg hg _

theorem weight_le_total (hg : ∀ x, 1 ≤ g x) (I : Window) (ha : a ∈ T) :
    (I.move a).weight g ≤ I.total g T :=
  single_le_sum (f := fun t => (I.move t).weight g) (fun _ _ => weight_nonneg hg _) ha

theorem base_le_total (hg : ∀ x, 1 ≤ g x) (I : Window) (ht : 0 ∈ T) :
    I.weight g ≤ I.total g T := by simpa using weight_le_total hg I ht

theorem length_le (hg : ∀ x, 1 ≤ g x) (I : Window) : (I.n : ℝ) ≤ I.weight g := by
  simpa using (sum_le_sum (s := I.points) (f := fun _ => (1 : ℝ)) (g := g)
    (fun x _ => hg x))

theorem at_origin (G : Profile → ℝ) (P : Profile) (I : Window) :
    I.weight (fun x => G (translate x P)) = intervalWeight G I.l I.n P := by
  have hs : I.points = (range I.n).image (fun i : ℕ => I.l + (i : ℤ)) := by
    ext x
    rw [mem_points, mem_image]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨(x-I.l).toNat, mem_range.mpr (by omega), by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have := mem_range.mp hi
      omega
  rw [weight, hs, sum_image]
  · rfl
  · intro i _ j _ he
    exact_mod_cast add_left_cancel he

@[simp] theorem total_singleton (g : ℤ → ℝ) (I : Window) :
    I.total g {0} = I.weight g := by simp [total]

end Window
#print axioms sum_lower
#print axioms run_growth
#print axioms Window.project
#print axioms Window.at_origin
end MaskInduction
