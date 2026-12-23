import MaskInductionPiece

/-!
# Grouping terminal pieces

Small progression supports are grouped by their cardinality. The other
unpadded pieces are grouped by the ceiling of 2000 times the deficit,
with a single bounded group for supports below the critical size. We
require only the projection estimate from the packing lemma on each
such group. The original mask, windows and grouping may all depend on
the current candidate.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction

def price (θ : Params) (c : Scale) (k : ℕ) : ℝ :=
  c.C * ((k : ℝ)+1) * (2 : ℝ)^(packRate θ * k)

theorem price_nonneg (θ : Params) (c : Scale) (k : ℕ) : 0 ≤ price θ c k := by
  have := c.pos
  unfold price
  positivity

variable {θ : Params} {c : Scale} {D T : Finset ℤ} {P : Profile} {g : ℤ → ℝ}
    {b : Bool} {I : Window} {C : ℕ → ℝ}

/-- A uniform finite-sum estimate for any labels and any selection of
    groups, including the empty collection. -/
theorem sum_groups (S : Finset ℕ) (label : ℕ → ℕ) (f : ℕ → ℝ)
    {v : ℝ} (hv : 0 < v - packRate θ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ k : ℕ, ∑ i ∈ S with label i = k, f i ≤
      ((k : ℝ)+1) * price θ c k * M) :
    ∑ i ∈ S, decay v (label i) * f i ≤
      series (v - packRate θ) * c.C * M := by
  have hmap : ∀ i ∈ S, label i ∈ S.image label := fun _ => mem_image_of_mem label
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ S.image label, envelope (v - packRate θ) k * c.C * M := by
      apply sum_le_sum
      intro k _
      have he : ∑ i ∈ S with label i = k, decay v (label i) * f i =
          decay v k * ∑ i ∈ S with label i = k, f i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      rw [he]
      refine (mul_le_mul_of_nonneg_left (h k) (decay_pos _ _).le).trans ?_
      rw [price, envelope, ← absorb]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (envelope_sum hv _) c.pos.le) hm

def recursiveFactor (θ : Params) (c : Scale) :=
  c.C * recConst θ c * series (recRate θ - packRate θ) * c.C

def weightedFactor (θ : Params) (c : Scale) :=
  c.C * c.C * weightedConst θ c * series (weightedRate θ - packRate θ) * c.C

theorem recursiveFactor_nonneg (θ : Params) (c : Scale) : 0 ≤ recursiveFactor θ c :=
  mul_nonneg (mul_nonneg (mul_nonneg c.pos.le (recConst_pos _ _).le)
    (series_nonneg _)) c.pos.le

theorem weightedFactor_nonneg (θ : Params) (c : Scale) : 0 ≤ weightedFactor θ c :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg c.pos.le c.pos.le)
    (weightedConst_pos _ _).le) (series_nonneg _)) c.pos.le

/-- Natural labels allow equal numerical window parameters on distinct pieces. -/
structure Family where
  ids : Finset ℕ
  atId : ℕ → Piece

namespace Family

def bill (L : Family) (P : Profile) (b : Bool) (T : Finset ℤ) :=
  ∑ i ∈ L.ids, (L.atId i).tests P b T

def shortLabel (L : Family) (i : ℕ) := (L.atId i).F.z

def longLabel (L : Family) (c : Scale) (i : ℕ) := (L.atId i).F.group c

def grouped (L : Family) (θ : Params) (c : Scale) (I : Window)
    (g : ℤ → ℝ) (label : ℕ → ℕ) : Prop :=
  ∀ k, Packed (L.ids.filter fun i => label i = k)
    (fun i => (L.atId i).J) (fun i => supp (L.atId i).F.H) I g (price θ c k)

structure Recursive (L : Family) (θ : Params) (c : Scale)
    (I : Window) (g : ℤ → ℝ) : Prop where
  contained : ∀ i ∈ L.ids, (L.atId i).Inside c I
  short : ∀ i ∈ L.ids, (L.atId i).F.l < c.threshold
  packing : L.grouped θ c I g L.shortLabel

structure Weighted (L : Family) (θ : Params) (c : Scale)
    (I : Window) (g : ℤ → ℝ) : Prop where
  contained : ∀ i ∈ L.ids, (L.atId i).Inside c I
  long : ∀ i ∈ L.ids, c.threshold ≤ (L.atId i).F.l
  step : ∀ i ∈ L.ids, ∀ j ∈ (L.atId i).slots, (L.atId i).F.d ≤ ((L.atId i).W j).n
  packing : L.grouped θ c I g (L.longLabel c)

variable {L : Family}

/-- Fixed-support packing after summing over all original shifts. -/
theorem Recursive.fixed (h : L.Recursive θ c I g) (hg : ∀ x, 1 ≤ g x)
    (T : Finset ℤ) (z : ℕ) :
    ∑ i ∈ L.ids with L.shortLabel i = z,
      (L.atId i).J.total g (maskSum T (supp (L.atId i).F.H)) ≤
        z * price θ c z * I.total g T := by
  apply (h.packing z).original_shifts hg T
  · exact fun _ hi => (mem_filter.mp hi).2
  · exact fun _ _ => ⟨0, supp_zero _⟩

theorem Recursive.sum (h : L.Recursive θ c I g) (hg : ∀ x, 1 ≤ g x) (T : Finset ℤ) :
    ∑ i ∈ L.ids, decay (recRate θ) (L.shortLabel i) *
      (L.atId i).J.total g (maskSum T (supp (L.atId i).F.H)) ≤
        series (recRate θ - packRate θ) * c.C * I.total g T := by
  apply sum_groups (c := c) _ _ _ (rec_gap θ) (Window.total_nonneg hg _ _)
  intro z
  exact (h.fixed hg T z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (price_nonneg _ _ _))
    (Window.total_nonneg hg _ _))

theorem Weighted.sum (h : L.Weighted θ c I g) (hg : ∀ x, 1 ≤ g x) :
    ∑ i ∈ L.ids, decay (weightedRate θ) (L.longLabel c i) *
      ((L.atId i).J.move (L.atId i).F.anchor).weight g ≤
        series (weightedRate θ - packRate θ) * c.C * I.weight g := by
  apply sum_groups (c := c) _ _ _ (weighted_gap θ) (Window.weight_nonneg hg _)
  intro k
  have ha := (h.packing k).anchor (e := fun i => (L.atId i).F.anchor)
    (fun i _ => (L.atId i).F.run.first (L.atId i).F.positive)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (Window.weight_nonneg hg _))
  exact le_mul_of_one_le_left (price_nonneg _ _ _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem Recursive.bound (h : L.Recursive θ c I g) (hg : ∀ x, 1 ≤ g x)
    (hs : Stability θ c) (hi : I.valid D T) (hn : ¬ HasRun T c.K)
    (hc : Antitone C) (hC : ∀ s, 0 ≤ C s)
    (ih : ∀ J : Window, J.n < I.n → ∀ W, J.valid D W → Bound θ C P g b J W) :
    L.bill P b T ≤ recursiveFactor θ c * decay (stepRate θ c.K) T.card *
      C (T.card+1) * decay (sigma θ) T.card * I.total g T := by
  have hp := sum_le_sum (s := L.ids) (fun i him =>
    Piece.recursive hg hs hi hn hc hC ih (h.contained i him) (h.short i him))
  rw [← mul_sum] at hp
  refine hp.trans ?_
  have hn' := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg c.pos.le (recConst_pos θ c).le)
      (decay_pos (sigma θ) T.card).le) (decay_pos (stepRate θ c.K) T.card).le)
    (hC (T.card+1))
  refine (mul_le_mul_of_nonneg_left (h.sum hg T) hn').trans ?_
  unfold recursiveFactor
  exact le_of_eq (by ring)

theorem Weighted.bound (h : L.Weighted θ c I g) (hg : ∀ x, 1 ≤ g x)
    (hs : Stability θ c) (hi : I.valid D T) (hp : Progressions θ c D P g b) :
    L.bill P b T ≤ weightedFactor θ c * decay (sigma θ) T.card * I.total g T := by
  have htest := sum_le_sum (s := L.ids) (fun i him =>
    Piece.weighted hg hs hi hp (h.contained i him) (h.long i him) (h.step i him))
  rw [← mul_sum] at htest
  refine htest.trans ?_
  have hn := mul_nonneg
    (mul_nonneg (mul_nonneg c.pos.le c.pos.le) (weightedConst_pos θ c).le)
    (decay_pos (sigma θ) T.card).le
  apply (mul_le_mul_of_nonneg_left (h.sum hg) hn).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Window.base_le_total hg I hi.1)
    (mul_nonneg (weightedFactor_nonneg θ c) (decay_pos _ _).le))
  unfold weightedFactor
  exact le_of_eq (by ring)

end Family
#print axioms sum_groups
#print axioms Family.Recursive.fixed
#print axioms Family.Recursive.bound
#print axioms Family.Weighted.bound
end MaskInduction
