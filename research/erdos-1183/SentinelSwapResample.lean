import SentinelSwapPaths

/-!
# Resampling a support with at most one prescribed coordinate

A counting injection exchanges the two copies on one support with a fresh
independent pair. All other tested conditions must use disjoint supports.
Restricting the fresh first copy at at most one site costs at most the
size of the alphabet. The same argument treats one-copy forbidden events
and two-copy mixture events.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelSwap
open Real Finset
open scoped Classical

variable {V G E : Type}

def paste (S : Finset V) (x y : Word V G) : Word V G :=
  fun i => if i ∈ S then y i else x i

def replaceOn (S : Finset V) (r u : Pair V G) : Pair V G :=
  (paste S r.1 u.1, paste S r.2 u.2)

theorem replaceOn_flip (S : Finset V) (r u : Pair V G) :
    replaceOn S (replaceOn S r u) (replaceOn S u r) = r := by
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [replaceOn, paste, h]

theorem resample_involutive (S : Finset V) :
    Function.Involutive (fun z : Pair V G × Pair V G =>
      (replaceOn S z.1 z.2, replaceOn S z.2 z.1)) :=
  fun _ => Prod.ext (replaceOn_flip ..) (replaceOn_flip ..)

namespace System
variable (L : System V G E)

theorem present_local {a : E} {r u : Pair V G} (h : L.Present a r)
    (he : ∀ i ∈ L.supp a, u.1 i = r.1 i ∧ u.2 i = r.2 i) : L.Present a u := by
  obtain ⟨z, hz, hb⟩ := h
  refine ⟨z, ?_, hb⟩
  intro i hi
  rw [(he i hi).1, (he i hi).2]
  exact hz i hi

theorem avoid_paste {S : Finset V} {F : Finset E} {x : Word V G}
    (h : L.Avoid F x) (hd : ∀ a ∈ F, Disjoint S (L.supp a)) (y : Word V G) :
    L.Avoid F (paste S x y) := by
  intro a ha hb
  exact h a ha ((L.locality a _ x fun _ hi =>
    if_neg (disjoint_right.mp (hd a ha) hi)).mp hb)

def Light (F : Finset E) (J : Finset V) : Prop :=
  ∀ a ∈ F, (J ∩ L.supp a).card ≤ 1

variable [Fintype V] [Fintype G]

def world (V G : Type) [Fintype V] [Fintype G] : Finset (Pair V G) :=
  (univ : Finset (Word V G)) ×ˢ univ

@[simp] theorem mem_world (r : Pair V G) : r ∈ world V G := by simp [world]

theorem fixed_antitone {F H : Finset E} (h : H ⊆ F) (J : Finset V) (s : Word V G) :
    L.fixed F J s ⊆ L.fixed H J s := by
  intro x hx
  rw [mem_fixed] at hx ⊢
  exact ⟨fun a ha => hx.1 a (h ha), hx.2⟩

theorem good_antitone {F H : Finset E} (h : H ⊆ F) : L.good F ⊆ L.good H := by
  intro x hx
  rw [mem_good] at hx ⊢
  exact fun a ha => hx a (h ha)

@[simp] theorem fixed_empty (F : Finset E) (s : Word V G) :
    L.fixed F ∅ s = L.good F := by
  ext x
  simp [Pins]

@[simp] theorem good_empty : L.good ∅ = univ := by
  ext x
  simp [Avoid]

variable [AddGroup G]

theorem world_nonempty : (world V G).Nonempty :=
  ⟨(fun _ => 0, fun _ => 0), mem_world _⟩

private theorem pin_cost (T : Finset V) (s : Word V G) (ht : T.card ≤ 1) :
    ∃ Y : Finset (Pair V G), (world V G).card ≤ Fintype.card G * Y.card ∧
      ∀ r ∈ Y, Pins T s r.1 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨world V G, Nat.le_mul_of_pos_left _ Fintype.card_pos, by simp [Pins]⟩
  let P := fun r : Pair V G => r.1 i = s i
  refine ⟨(world V G).filter P, ?_, ?_⟩
  · have h : prob (world V G) P = 1 / (Fintype.card G : ℝ) := by
      unfold world P
      rw [prob_fst _ univ_nonempty (fun x : Word V G => x i = s i)]
      exact uniform_of_shift _ univ_nonempty (fun _ _ _ => mem_univ _) i (s i)
    rw [prob_eq] at h
    have hc := (div_eq_div_iff (card_pos_real world_nonempty).ne'
      (show (Fintype.card G : ℝ) ≠ 0 by exact_mod_cast Fintype.card_pos.ne')).mp h
    rw [one_mul, mul_comm] at hc
    exact_mod_cast hc.symm.le
  · intro r hr j hj
    rw [card_le_one.mp ht j hj i hi]
    exact (mem_filter.mp hr).2

/-- Resampling bound in cardinal form. The set B need not be nonempty. -/
private theorem resample_count (a : E) (B : Finset (Pair V G))
    (J : Finset V) (s : Word V G) (ht : (J ∩ L.supp a).card ≤ 1)
    (hclose : ∀ r ∈ B, ∀ u, Pins (J ∩ L.supp a) s u.1 → replaceOn (L.supp a) r u ∈ B) :
    ((B.filter (L.Present a)).card : ℝ) ≤
      Fintype.card G * prob (world V G) (L.Present a) * B.card := by
  obtain ⟨Y, hy, hp⟩ := pin_cost _ s ht
  let S := L.supp a
  let D := (world V G).filter (L.Present a)
  let A := B.filter (L.Present a)
  have hinj : (A ×ˢ Y).card ≤ (B ×ˢ D).card := by
    refine card_le_card_of_injOn _ ?_ (resample_involutive S).injective.injOn
    rintro ⟨r, u⟩ h
    obtain ⟨hr, hu⟩ := mem_product.mp h
    obtain ⟨hrB, hrD⟩ := mem_filter.mp hr
    refine mem_product.mpr ⟨hclose r hrB u (hp u hu), mem_filter.mpr
      ⟨mem_world _, L.present_local hrD ?_⟩⟩
    intro i hi
    exact ⟨if_pos hi, if_pos hi⟩
  rw [card_product, card_product] at hinj
  have hc : A.card * (world V G).card ≤ Fintype.card G * D.card * B.card := by
    calc
      _ ≤ A.card * (Fintype.card G * Y.card) := Nat.mul_le_mul_left _ hy
      _ = Fintype.card G * (A.card * Y.card) := by ring
      _ ≤ Fintype.card G * (B.card * D.card) := Nat.mul_le_mul_left _ hinj
      _ = _ := by ring
  rw [prob_eq, ← mul_div_assoc, div_mul_eq_mul_div]
  exact (le_div_iff₀ (card_pos_real world_nonempty)).mpr (by exact_mod_cast hc)

/-- A fresh mixture can be tested after imposing disjoint conditions in
either copy and requiring any set of other disjoint mixtures. -/
theorem isolated_count (a : E) (F H X : Finset E) (J : Finset V) (s : Word V G)
    (ht : (J ∩ L.supp a).card ≤ 1)
    (hf : ∀ b ∈ F, Disjoint (L.supp a) (L.supp b))
    (hh : ∀ b ∈ H, Disjoint (L.supp a) (L.supp b))
    (hx : ∀ b ∈ X, Disjoint (L.supp a) (L.supp b)) :
    (((L.fixed F J s ×ˢ L.good H).filter (L.Active (insert a X))).card : ℝ) ≤
      Fintype.card G * prob (world V G) (L.Present a) *
        ((L.fixed F J s ×ˢ L.good H).filter (L.Active X)).card := by
  let B := (L.fixed F J s ×ˢ L.good H).filter (L.Active X)
  have he : (L.fixed F J s ×ˢ L.good H).filter (L.Active (insert a X)) =
      B.filter (L.Present a) := by
    ext r
    simp only [B, mem_filter, Active, forall_mem_insert, and_comm, and_left_comm]
  rw [he]
  apply L.resample_count a B J s ht
  intro r hr u hu
  simp only [B, mem_filter, mem_product, mem_fixed, mem_good] at hr ⊢
  obtain ⟨⟨⟨hrf, hrp⟩, hrh⟩, hrx⟩ := hr
  refine ⟨⟨⟨L.avoid_paste hrf hf _, ?_⟩, L.avoid_paste hrh hh _⟩, ?_⟩
  · intro i hi
    by_cases h : i ∈ L.supp a
    · exact (if_pos h).trans (hu i (mem_inter.mpr ⟨hi, h⟩))
    · exact (if_neg h).trans (hrp i hi)
  · intro b hb
    refine L.present_local (hrx b hb) ?_
    intro i hi
    have hn := disjoint_right.mp (hx b hb) hi
    exact ⟨if_neg hn, if_neg hn⟩

/-- The single-copy version follows by adjoining an independent word.
A violation in the first word is always a forbidden mixture. -/
theorem isolated_bad (a : E) (F : Finset E) (J : Finset V) (s : Word V G)
    (ht : (J ∩ L.supp a).card ≤ 1)
    (hf : ∀ b ∈ F, Disjoint (L.supp a) (L.supp b)) :
    (((L.fixed F J s).filter (L.bad a)).card : ℝ) ≤
      Fintype.card G * prob (world V G) (L.Present a) * (L.fixed F J s).card := by
  let U := (univ : Finset (Word V G))
  have hu : 0 < (U.card : ℝ) := card_pos_real univ_nonempty
  have h := L.isolated_count a F ∅ ∅ J s ht hf (by simp) (by simp)
  have hsub : ((L.fixed F J s).filter (L.bad a) ×ˢ U) ⊆
      (L.fixed F J s ×ˢ L.good ∅).filter (L.Active (insert a ∅)) := by
    intro r hr
    obtain ⟨hrx, _⟩ := mem_product.mp hr
    obtain ⟨hrf, hb⟩ := mem_filter.mp hrx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hrf, by simp⟩, ?_⟩
    intro b hb'
    have he : b = a := by simpa using hb'
    exact he.symm ▸ (show L.Present a r from ⟨r.1, fun _ _ => Or.inl rfl, hb⟩)
  have haux := le_trans (Nat.cast_le.mpr (card_le_card hsub)) h
  have he : (L.fixed F J s ×ˢ L.good ∅).filter (L.Active ∅) = L.fixed F J s ×ˢ U := by
    ext r
    simp [U, Active, good_empty]
  rw [he, card_product, card_product, Nat.cast_mul, Nat.cast_mul, ← mul_assoc] at haux
  exact (mul_le_mul_iff_left₀ hu).mp haux

#print axioms isolated_count
#print axioms isolated_bad
end System
end SentinelSwap
end
