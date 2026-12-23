import ForcedWordStage
import ForcedWordTail

/-!
# One exceptional event for every selected half

An array of at most 2 B m 2^m sites suffices both for a single
medium-length word and for a full window of starts. Apply the stage
estimate once to that deterministic array. This verifies the long
stage input and the large-length part of the short-window bound.
-/

set_option autoImplicit false
open Finset PilotTransfer WindowMoment
open scoped Classical
noncomputable section

namespace ForcedWord

variable {Ω Y L : Type} {N m x d k : ℕ} {c : Config} {θ : Params}
  {p A β ε : ℝ} {μ : Law Ω} {ν : Law Y} {s : Ω → Sign}
  {ξ : Y → Effect} {slow : ℕ → L}

/-- A uniform upper tail, at each prescribed finite set of positions. -/
def ArrayTail (c : Config) (N : ℕ) (slow : ℕ → L) (μ : Law Ω) (s : Ω → Sign) (β : ℝ) : Prop :=
  ∀ m ≥ c.start, ∀ S ⊆ range N, S.card ≤ 2*c.h m * 2^m →
    μ.prob (fun w => ¬GoodArray c slow (s w) m S) ≤ exception β m

theorem array_size (c : Config) (m : ℕ) :
    2*c.h m * 2^m ≤ 2^((2*c.B+1)*m) := by
  calc
    _ ≤ 2^(2*c.h m) * 2^m := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = _ := by rw [← pow_add, Config.h]; congr 1; ring

theorem ArrayTail.stages (ha : ArrayTail c N slow μ s β) :
    StageTail c N slow μ s β := by
  apply StageTail.of_event
  intro m x d k hm hd hf _ hk
  let S := (range k).image fun j => x+j*d
  have hs : S ⊆ range N := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (hf j (mem_range.mp hj))
  have hn : S.card ≤ 2*c.h m * 2^m :=
    card_image_le.trans ((card_range k).le.trans (hk.le.trans (Nat.le_mul_of_pos_right _
      (by positivity))))
  have hS : On S x d k := fun j hj => mem_image_of_mem _ (mem_range.mpr hj)
  exact ⟨_, ha m hm S hs hn, fun _ _ h => GoodArray.halves h hm hd hf hS⟩

theorem ArrayTail.long (ha : ArrayTail c N slow μ s β) (H : Supports c N slow p ν ξ)
    (hp : p^2 ≤ 1) (hq : Strong p θ.p A) (hc : Cutoffs c ε θ)
    (hdec : Decay c β θ.longConst) (ht : Long ε θ d k)
    (hfit : Inside N x d k) (b : Bool) (a : ℕ) :
    (2:ℝ) ^ (a*k) * (pilot μ ν s ξ θ.p).prob (longFailure A b d k x) ≤ θ.longConst a :=
  H.long_bound hp hq hc ha.stages hdec ht hfit b a

theorem ArrayTail.full_window (ha : ArrayTail c N slow μ s β) (H : Supports c N slow p ν ξ)
    (hp : p^2 ≤ 1) (hq : Strong p θ.p A) (hA : 1 ≤ A)
    (hm : c.start ≤ m) (hd : AtScale m d) (hfit : x + windowSpan d k ≤ N)
    (hk : 2*c.t m ≤ k) (b : Bool) :
    (pilot μ ν s ξ θ.p).prob (windowFailure θ b d k x) ≤ exception β m := by
  refine (H.window_prob μ s hp hq hA hm hd hfit hk b).trans ?_
  by_cases hu : k < 2*c.h m
  · let S := (range (k*d)).image (fun j => x+j)
    have hs : S ⊆ range N := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have he := mem_range.mp hj
      unfold windowSpan at hfit
      exact mem_range.mpr (by omega)
    have hn : S.card ≤ 2*c.h m * 2^m :=
      card_image_le.trans ((card_range _).le.trans (Nat.mul_le_mul hu.le hd.2))
    have hS : ∀ i < d, On S (x+i) d k := by
      intro i hi j hj
      refine mem_image.mpr ⟨i+j*d, mem_range.mpr ?_, (Nat.add_assoc _ _ _).symm⟩
      calc
        _ < d+j*d := Nat.add_lt_add_right hi _
        _ = (j+1)*d := by rw [Nat.succ_mul, Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_right d hj
    refine le_trans ?_ (ha m hm S hs hn)
    apply Law.mono
    intro w _
    by_cases hg : GoodArray c slow (s w) m S
    · have he : ∀ i < d, Halves c slow (s w) m (x+i) d k :=
        fun i hi => hg.halves hm hd (window_inside hfit hi) (hS i hi)
      have hn' : ¬(k < 2*c.h m ∧ ¬∀ i < d, Halves c slow (s w) m (x+i) d k) :=
        fun h => h.2 he
      unfold ind
      rw [if_neg hn']
      split <;> norm_num
    · unfold ind
      rw [if_pos hg]
      split <;> norm_num
  · simp only [hu, false_and, Law.prob, Law.expect, ind, if_false, mul_zero, sum_const_zero]
    exact (Real.exp_pos _).le

theorem Decay.window {K : ℕ → ℝ} (h : Decay c β K) (hd : AtScale m d) (a : ℕ) :
    (d:ℝ)^a * exception β m ≤ K a := by
  have hm : m ≤ 2*c.h m := by
    have ht : m ≤ c.h m := Nat.le_mul_of_pos_left m (by have := c.B_large; omega)
    omega
  have he : (d:ℝ) ≤ 2^m := by exact_mod_cast hd.2
  refine le_trans ?_ (h.bound a m m hm)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Nat.mul_comm a m, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) he _

#print axioms ArrayTail.stages
#print axioms ArrayTail.long
#print axioms ArrayTail.full_window
#print axioms Decay.window

end ForcedWord
