import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exchange of two replicas of a constrained word

This module proves the two-copy comparison in the separation lemma for
auxiliary symbols. Forbidden events have arbitrary finite supports and
depend only on the symbols there. Each edge is present precisely when
some mixture of the two words realizes its forbidden event.

The exchange preserves the hypergraph, all constraints and the prescribed
values on the first word. The finite counting argument works for every
symbol predicate and requires only nonempty conditioning sets. For any
finite additive group, translation invariance gives the exact uniform
one-site marginal used in `sentinels:swap`. No estimate on the probability
of a connecting path is assumed or needed for this comparison.

The full lemma is `SentinelSwap.System.Hyp.calibration` in
`SentinelSwapProjection`. Import that module to obtain all six files.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelSwap
open Finset
open scoped Classical

section Counting
variable {α β : Type}

/-- Probability under the uniform law on a finite sample space. -/
def prob (B : Finset α) (P : α → Prop) : ℝ :=
  ((B.filter P).card : ℝ) / B.card

theorem prob_eq (B : Finset α) (P : α → Prop) [DecidablePred P] :
    prob B P = ((B.filter P).card : ℝ) / B.card := by
  unfold prob
  congr

theorem card_pos_real {B : Finset α} (h : B.Nonempty) : 0 < (B.card : ℝ) := by
  exact_mod_cast card_pos.mpr h

theorem prob_mono {B : Finset α} {P Q : α → Prop}
    (h : ∀ x ∈ B, P x → Q x) : prob B P ≤ prob B Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show B.filter P ⊆ B.filter Q from fun x hx =>
    let ⟨hxB, hp⟩ := mem_filter.mp hx
    mem_filter.mpr ⟨hxB, h x hxB hp⟩)

theorem prob_nonneg (B : Finset α) (P : α → Prop) : 0 ≤ prob B P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prob_union (B : Finset α) (P Q : α → Prop) :
    prob B (fun x => P x ∨ Q x) ≤ prob B P + prob B Q := by
  rw [prob_eq, prob_eq _ P, prob_eq _ Q, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le (B.filter P) (B.filter Q))
  intro x hx
  obtain ⟨hb, hp | hq⟩ := mem_filter.mp hx
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb, hp⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hb, hq⟩))

theorem prob_fst (A : Finset α) {B : Finset β} (hB : B.Nonempty) (P : α → Prop) :
    prob (A ×ˢ B) (fun r => P r.1) = prob A P := by
  unfold prob
  erw [filter_product_left P, card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (card_pos_real hB).ne'

theorem prob_snd {A : Finset α} (hA : A.Nonempty) (B : Finset β) (P : β → Prop) :
    prob (A ×ˢ B) (fun r => P r.2) = prob B P := by
  unfold prob
  erw [filter_product_right P, card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ (card_pos_real hA).ne'

theorem prob_involution {B : Finset α} {f : α → α} (hf : Function.Involutive f)
    (hB : ∀ x ∈ B, f x ∈ B) (P : α → Prop) :
    prob B P = prob B (fun x => P (f x)) := by
  unfold prob
  congr 2
  refine card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_
    (fun x _ => hf x) (fun x _ => hf x)
  · intro x hx
    obtain ⟨h, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hB x h, (hf x).symm ▸ hp⟩
  · intro x hx
    obtain ⟨h, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hB x h, hp⟩

/-- An involution pairing the observations away from the exceptional event
bounds their probability difference by the exceptional probability. -/
theorem prob_exchange {B : Finset α} {f : α → α} (hf : Function.Involutive f)
    (hB : ∀ x ∈ B, f x ∈ B) (P Q D : α → Prop)
    (hex : ∀ x, ¬D x → (P (f x) ↔ Q x)) : |prob B P - prob B Q| ≤ prob B D := by
  rw [prob_involution hf hB P]
  have h₁ : prob B (fun x => P (f x)) ≤ prob B Q + prob B D := by
    refine le_trans (prob_mono ?_) (prob_union B Q D)
    intro x _ hx
    exact or_iff_not_imp_right.mpr fun hd => (hex x hd).mp hx
  have h₂ : prob B Q ≤ prob B (fun x => P (f x)) + prob B D := by
    refine le_trans (prob_mono ?_) (prob_union B _ D)
    intro x _ hx
    exact or_iff_not_imp_right.mpr fun hd => (hex x hd).mpr hx
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Counting

abbrev Word (V G : Type) := V → G
abbrev Pair (V G : Type) := Word V G × Word V G

/-- A local system, indexed by a type of event names. The finite family in
use is a separate parameter, so constraints can be deleted. -/
structure System (V G E : Type) where
  supp : E → Finset V
  bad : E → Word V G → Prop
  locality : ∀ a x y, (∀ i ∈ supp a, x i = y i) → (bad a x ↔ bad a y)

variable {V G E : Type}

def Pins (J : Finset V) (s x : Word V G) : Prop := ∀ i ∈ J, x i = s i

namespace System
variable (L : System V G E) (F : Finset E) (J : Finset V) (v : V)

def Avoid (x : Word V G) : Prop := ∀ a ∈ F, ¬L.bad a x

def Present (a : E) (r : Pair V G) : Prop :=
  ∃ z : Word V G, (∀ i ∈ L.supp a, z i = r.1 i ∨ z i = r.2 i) ∧ L.bad a z

/-- The component of v is the least set containing v closed under each
present edge. Isolated vertices belong to their own components. -/
def Cluster (r : Pair V G) (i : V) : Prop :=
  ∀ T : V → Prop, T v →
    (∀ a ∈ F, L.Present a r → ∀ j ∈ L.supp a, T j → ∀ k ∈ L.supp a, T k) → T i

theorem cluster_root (r : Pair V G) : L.Cluster F v r v :=
  fun _ hv _ => hv

theorem cluster_edge {r : Pair V G} {a : E} (ha : a ∈ F) (hd : L.Present a r)
    {j k : V} (hj : j ∈ L.supp a) (hk : k ∈ L.supp a) :
    L.Cluster F v r j → L.Cluster F v r k :=
  fun h T hv he => he a ha hd j hj (h T hv he) k hk

def Collision (r : Pair V G) : Prop := ∃ i ∈ J, L.Cluster F v r i

def Flip (r : Pair V G) (i : V) : Prop :=
  ¬L.Collision F J v r ∧ L.Cluster F v r i

def exchange (r : Pair V G) : Pair V G :=
  (fun i => if L.Flip F J v r i then r.2 i else r.1 i,
   fun i => if L.Flip F J v r i then r.1 i else r.2 i)

theorem present_exchange (a : E) (r : Pair V G) :
    L.Present a (L.exchange F J v r) ↔ L.Present a r := by
  unfold Present
  apply exists_congr
  intro z
  apply and_congr_left'
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  by_cases h : L.Flip F J v r i
  · simp only [exchange, if_pos h, or_comm]
  · simp only [exchange, if_neg h]

theorem cluster_exchange (r : Pair V G) (i : V) :
    L.Cluster F v (L.exchange F J v r) i ↔ L.Cluster F v r i := by
  simp only [Cluster, present_exchange]

theorem flip_exchange (r : Pair V G) (i : V) :
    L.Flip F J v (L.exchange F J v r) i ↔ L.Flip F J v r i := by
  simp only [Flip, Collision, cluster_exchange]

theorem exchange_involutive : Function.Involutive (L.exchange F J v) := by
  intro r
  apply Prod.ext
  · funext i
    change (if L.Flip F J v (L.exchange F J v r) i then
      (L.exchange F J v r).2 i else (L.exchange F J v r).1 i) = r.1 i
    rw [if_congr (L.flip_exchange F J v r i) rfl rfl]
    by_cases h : L.Flip F J v r i <;> simp [exchange, h]
  · funext i
    change (if L.Flip F J v (L.exchange F J v r) i then
      (L.exchange F J v r).1 i else (L.exchange F J v r).2 i) = r.2 i
    rw [if_congr (L.flip_exchange F J v r i) rfl rfl]
    by_cases h : L.Flip F J v r i <;> simp [exchange, h]

theorem pins_exchange {s : Word V G} {r : Pair V G} (h : Pins J s r.1) :
    Pins J s (L.exchange F J v r).1 := by
  intro i hi
  have hn : ¬L.Flip F J v r i := fun hf => hf.1 ⟨i, hi, hf.2⟩
  simpa only [exchange, if_neg hn] using h i hi

/-- On a present edge all sites make the same exchange decision. On an
absent edge either output would itself be a forbidden mixture if it failed. -/
theorem avoid_exchange {r : Pair V G} (hx : L.Avoid F r.1) (hy : L.Avoid F r.2) :
    L.Avoid F (L.exchange F J v r).1 ∧ L.Avoid F (L.exchange F J v r).2 := by
  suffices h : ∀ a ∈ F, ¬L.bad a (L.exchange F J v r).1 ∧
      ¬L.bad a (L.exchange F J v r).2 from
    ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩
  intro a ha
  by_cases he : ∃ i ∈ L.supp a, L.Flip F J v r i
  · obtain ⟨i, hi, hflip⟩ := he
    by_cases hd : L.Present a r
    · have hall (j) (hj : j ∈ L.supp a) : L.Flip F J v r j :=
        ⟨hflip.1, L.cluster_edge F v ha hd hi hj hflip.2⟩
      exact ⟨fun hb => hy a ha ((L.locality a _ r.2 fun j hj =>
        if_pos (hall j hj)).mp hb), fun hb => hx a ha ((L.locality a _ r.1
        fun j hj => if_pos (hall j hj)).mp hb)⟩
    · rw [← L.present_exchange F J v a r] at hd
      exact ⟨fun hb => hd ⟨_, fun _ _ => Or.inl rfl, hb⟩,
        fun hb => hd ⟨_, fun _ _ => Or.inr rfl, hb⟩⟩
  · have hnone (j) (hj : j ∈ L.supp a) : ¬L.Flip F J v r j :=
      fun hf => he ⟨j, hj, hf⟩
    exact ⟨fun hb => hx a ha ((L.locality a _ r.1 fun j hj =>
      if_neg (hnone j hj)).mp hb), fun hb => hy a ha ((L.locality a _ r.2
      fun j hj => if_neg (hnone j hj)).mp hb)⟩

variable [Fintype V] [Fintype G]

def good : Finset (Word V G) := univ.filter (L.Avoid F)
def fixed (s : Word V G) : Finset (Word V G) := (L.good F).filter (Pins J s)

@[simp] theorem mem_good (x : Word V G) : x ∈ L.good F ↔ L.Avoid F x := by
  simp [good]

@[simp] theorem mem_fixed (s x : Word V G) :
    x ∈ L.fixed F J s ↔ L.Avoid F x ∧ Pins J s x := by
  simp [fixed]

theorem exchange_preserves (s : Word V G) (r : Pair V G)
    (h : r ∈ L.fixed F J s ×ˢ L.good F) :
    L.exchange F J v r ∈ L.fixed F J s ×ˢ L.good F := by
  simp only [mem_product, mem_fixed, mem_good] at h ⊢
  obtain ⟨hx, hy⟩ := L.avoid_exchange F J v (r := r) h.1.1 h.2
  exact ⟨⟨hx, L.pins_exchange F J v h.1.2⟩, hy⟩

/-- The comparison before using any symmetry of the alphabet. -/
theorem swap_comparison (s : Word V G) (h : (L.fixed F J s).Nonempty) (P : G → Prop) :
    |prob (L.fixed F J s) (fun x => P (x v)) - prob (L.good F) (fun y => P (y v))| ≤
      prob (L.fixed F J s ×ˢ L.good F) (L.Collision F J v) := by
  have h' : (L.good F).Nonempty := h.mono (filter_subset _ _)
  rw [← prob_fst _ h', ← prob_snd h (L.good F)]
  refine prob_exchange (L.exchange_involutive F J v) (L.exchange_preserves F J v s)
    _ _ _ ?_
  intro r hd
  have hf : L.Flip F J v r v := ⟨hd, L.cluster_root F v r⟩
  simp only [exchange, if_pos hf]

end System

section Translation
variable [Fintype G] [AddGroup G]

/-- Uniformity by translation, without assuming independence. -/
theorem uniform_of_shift (B : Finset (Word V G)) (hB : B.Nonempty)
    (hc : ∀ x ∈ B, ∀ t : G, (fun i => t + x i) ∈ B) (v : V) (g : G) :
    prob B (fun x => x v = g) = 1 / (Fintype.card G : ℝ) := by
  let f := fun t : G => B.filter (fun x => x v = t)
  have same (t : G) : (f t).card = (f g).card := by
    refine card_bij' (fun x _ i => g - t + x i) (fun x _ i => t - g + x i)
      ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hb, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hc x hb _, by simp only [he, sub_add_cancel]⟩
    · intro x hx
      obtain ⟨hb, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hc x hb _, by simp only [he, sub_add_cancel]⟩
    · intro x _
      funext i
      simp only [← add_assoc, sub_add_sub_cancel, sub_self, zero_add]
    · intro x _
      funext i
      simp only [← add_assoc, sub_add_sub_cancel, sub_self, zero_add]
  have hcB : B.card = Fintype.card G * (f g).card := by
    calc
      _ = ∑ t : G, (f t).card := by
        exact card_eq_sum_card_fiberwise (f := fun x : Word V G => x v)
          fun _ _ => mem_univ _
      _ = ∑ _t : G, (f g).card := sum_congr rfl fun t _ => same t
      _ = _ := by simp
  change ((f g).card : ℝ) / B.card = _
  apply (div_eq_div_iff (card_pos_real hB).ne'
    (by exact_mod_cast (Fintype.card_pos (α := G)).ne')).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast hcB.symm

namespace System

def Symmetric (L : System V G E) (F : Finset E) : Prop :=
  ∀ a ∈ F, ∀ x (t : G), L.bad a (fun i => t + x i) ↔ L.bad a x

variable [Fintype V] (L : System V G E) (F : Finset E)

theorem uniform (hs : L.Symmetric F) (h : (L.good F).Nonempty) (v : V) (g : G) :
    prob (L.good F) (fun x => x v = g) = 1 / (Fintype.card G : ℝ) := by
  refine uniform_of_shift _ h ?_ v g
  intro x hx t
  rw [mem_good] at hx ⊢
  exact fun a ha hb => hx a ha ((hs a ha x t).mp hb)

/-- Equation `sentinels:swap`, with the right side evaluated on two independent
uniform words subject to avoidance, the first also pinned on J. -/
theorem swap (hs : L.Symmetric F) (J : Finset V) (s : Word V G)
    (h : (L.fixed F J s).Nonempty) (v : V) (g : G) :
    |prob (L.fixed F J s) (fun x => x v = g) - 1 / (Fintype.card G : ℝ)| ≤
      prob (L.fixed F J s ×ˢ L.good F) (L.Collision F J v) := by
  rw [← L.uniform F hs (h.mono (filter_subset _ _)) v g]
  exact L.swap_comparison F J v s h (fun t => t = g)

end System
end Translation

#print axioms System.exchange_involutive
#print axioms System.exchange_preserves
#print axioms System.swap_comparison
#print axioms System.uniform
#print axioms System.swap

end SentinelSwap
end
