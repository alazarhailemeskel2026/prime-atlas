import ForcedWordScales

/-!
# From sentinel tests and stage signs to deterministic balance

Here Tests is exactly the three deterministic conditions on the finite
interval. The heavy set is computed on the indicated segment, counting
slow letters with multiplicity. Stage signs enter only through the
alternative in Eligible. No joint-law or independence hypothesis occurs
in these implications.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace ForcedWord

variable {L : Type} {c : Config} {N x d k m : ℕ} {s : Sign} {ξ : Effect}
  {slow : ℕ → L} {p : ℝ}

/-- Heavy positions are relative to the current word. -/
def heavy (slow : ℕ → L) (m x d k : ℕ) : Finset ℕ :=
  (range k).filter fun j =>
    (m:ℝ) ^ (4/100:ℝ) <
      (((range k).filter fun i => slow (x + i*d) = slow (x + j*d)).card:ℝ)

def Many (slow : ℕ → L) (m x d k : ℕ) : Prop :=
  k ≤ 2 * (heavy slow m x d k).card

def forced (ξ : Effect) (x d k : ℕ) : ℝ := total (fun n => mark (ξ n ≠ none)) x d k

def forcedAt (ξ : Effect) (b : Bool) (x d : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, mark (ξ (x + j*d) = some b)

def δ : ℝ := 1 / 10000

structure Tests (c : Config) (N : ℕ) (slow : ℕ → L) (p : ℝ) (ξ : Effect) : Prop where
  upper : ∀ {m x d k}, c.start ≤ m → AtScale m d → Inside N x d k →
    c.Main m k → c.ordinary m x d k → forced ξ x d k ≤ δ * k
  middle : ∀ {m x d k}, c.start ≤ m → AtScale m d → Inside N x d k →
    c.Middle m k → c.internal m x d k → Many slow m x d k → ∀ b,
      p^2 * k / 256 ≤ forcedAt ξ b x d (heavy slow m x d k)
  fixed : ∀ {m x d}, c.start ≤ m → AtScale m d → Inside N x d (c.h m) →
    c.internal m x d (c.h m) → ∀ b,
      p^2 * c.h m / 256 ≤ forcedAt ξ b x d (range (c.h m))

/-- Either ordinary balance before overriding the signs, or an internal
segment of at least half the length with many heavy occurrences. -/
def Eligible (c : Config) (slow : ℕ → L) (s : Sign) (m x d k : ℕ) : Prop :=
  (c.ordinary m x d k ∧ Balanced s (1/40) x d k) ∨
  ∃ i h, i+h ≤ k ∧ k ≤ 2*h ∧ c.internal m (x + i*d) d h ∧ Many slow m (x + i*d) d h

/-- The only stage input for a word between the two deterministic cutoffs. -/
def Halves (c : Config) (slow : ℕ → L) (s : Sign) (m x d k : ℕ) : Prop :=
  ∀ j < k / (2 * c.t m), Eligible c slow s m (c.selected m x d (c.t m) j) d (c.t m)

theorem override_cost (s : Sign) (ξ : Effect) (b : Bool) (x d k : ℕ) :
    count s b x d k ≤ count (favored s ξ) b x d k + forced ξ x d k := by
  simp only [count, total, forced]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  cases he : ξ (x + j*d) with
  | none =>
    by_cases ht : s (x + j*d) = b <;> simp [favored, he, mark, ht]
  | some z =>
    simp only [favored, he, Option.getD_some, mark, ne_eq, reduceCtorEq,
      not_false_eq_true, if_true]
    split_ifs <;> norm_num

theorem forced_le (s : Sign) (ξ : Effect) (b : Bool) {J : Finset ℕ} (hj : J ⊆ range k) :
    forcedAt ξ b x d J ≤ count (favored s ξ) b x d k := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hj (f := fun j =>
    mark (favored s ξ (x + j*d) = b)) (fun _ _ _ => mark_nonneg _))
  apply sum_le_sum
  intro j _
  by_cases h : ξ (x + j*d) = some b
  · simp [favored, mark, h]
  · simpa only [mark, if_neg h] using mark_nonneg (favored s ξ (x + j*d) = b)

namespace Tests

variable (H : Tests c N slow p ξ)
include H

theorem main (hp : p^2 ≤ 1) (hm : c.start ≤ m) (hd : AtScale m d)
    (hfit : Inside N x d k) (hk : c.Main m k) (hs : Eligible c slow s m x d k) :
    Balanced (favored s ξ) (p^2/512) x d k := by
  intro b
  rcases hs with ⟨ho, hb⟩ | ⟨i, h, hi, hh, hint, hmany⟩
  · have hu := H.upper hm hd hfit hk ho
    unfold δ at hu
    linarith [override_cost s ξ b x d k, hb b,
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg k), Nat.cast_nonneg (α := ℝ) k]
  · have he : (k:ℝ) ≤ 2*h := by exact_mod_cast hh
    have ht : (h:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
    have hk' : c.Middle m h := ⟨by linarith [hk.1], ht.trans hk.2⟩
    have hlow := H.middle hm hd (hfit.sub hi) hk' hint hmany b
    have hs' := hlow.trans (forced_le s ξ b (filter_subset _ _))
    refine le_trans ?_ (hs'.trans (count_sub (favored s ξ) b hi))
    linarith [mul_le_mul_of_nonneg_left he (sq_nonneg p)]

/-- The stage-sensitive range. The argument also holds at all larger
lengths provided the same conditions on the selected halves. -/
theorem medium (hp : p^2 ≤ 1) (hm : c.start ≤ m) (hd : AtScale m d)
    (hfit : Inside N x d k) (hk : 2*c.t m ≤ k) (hs : Halves c slow s m x d k) :
    Balanced (favored s ξ) (p^2/2048) x d k := by
  rw [show p^2/2048 = p^2/512 / 4 by ring]
  apply c.collect m (by positivity) (c.t_pos hm) hk
  intro j hj
  have hv := c.selected_valid hd (c.main_le_h (c.t_main hm)) hfit hj
  exact H.main hp hm hd hv.1 (c.t_main hm) (hs j hj)

/-- Above the second cutoff no condition on the stage signs remains. -/
theorem large (s : Sign) (hm : c.start ≤ m) (hd : AtScale m d)
    (hfit : Inside N x d k) (hk : 2*c.h m ≤ k) :
    Balanced (favored s ξ) (p^2/1024) x d k := by
  rw [show p^2/1024 = p^2/256 / 4 by ring]
  apply c.collect m (by positivity) (c.h_pos hm) hk
  intro j hj b
  have hv := c.selected_valid hd (le_refl (c.h m)) hfit hj
  rw [div_mul_eq_mul_div]
  exact (H.fixed hm hd hv.1 hv.2 b).trans (forced_le s ξ b Subset.rfl)

end Tests

namespace Config

variable (c : Config)

def smallLimit := 2^(c.start-1)
def jump (d : ℕ) := c.smallLimit / d + 1
def C₀ := 2*c.h c.start * (c.smallLimit + 1)

theorem jump_pos (d : ℕ) : 0 < c.jump d := Nat.succ_pos _

theorem jump_scale (hd : 0 < d) (hs : d ≤ c.smallLimit) :
    AtScale c.start (c.jump d * d) := by
  have h₂ : 2^c.start = 2 * c.smallLimit := by
    have he : c.start-1+1 = c.start := Nat.sub_add_cancel (by have := c.start_large; omega)
    exact (congrArg (fun n : ℕ => 2^n) he.symm).trans (pow_succ' _ _)
  unfold AtScale
  change c.smallLimit < _ ∧ _
  rw [h₂, jump, Nat.succ_mul]
  have he := Nat.div_add_mod c.smallLimit d
  rw [Nat.mul_comm d] at he
  have hm := Nat.mod_lt c.smallLimit hd
  omega

theorem jump_length (hk : c.C₀ ≤ k) (hi : x < c.jump d) :
    2*c.h c.start ≤ lengthAt k (c.jump d) x := by
  apply lengthAt_lower hi
  exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.div_le_self c.smallLimit d))).trans hk

end Config

/-- The residue classes at a small step have dyadic scale start.
This proof retains the density from the full-length assertion. -/
theorem Tests.small (H : Tests c N slow p ξ) (s : Sign) (hd : 0 < d)
    (hs : d ≤ c.smallLimit) (hfit : Inside N x d k) (hk : c.C₀ ≤ k) :
    Balanced (favored s ξ) (p^2/1024) x d k := by
  apply residues (c.jump_pos d)
  intro i hi
  exact H.large s le_rfl (c.jump_scale hd hs) (hfit.residue hi) (c.jump_length hk hi)

#print axioms Tests.main
#print axioms Tests.medium
#print axioms Tests.large
#print axioms Tests.small

end ForcedWord
