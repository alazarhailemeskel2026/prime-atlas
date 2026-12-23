import GeoLabelRates
import Mathlib.Data.Finset.Sort

/-!
# Variable sites and unrestricted representatives

A configuration consists of the length and four ordered positions.
The positions may have equal prescribed values. A row through four
distinct variables always admits such a configuration. Ordering their
positions, and recording which variable is seen at each, costs at most
19 log₂ m bits when the length is at most m². The same counting rule
allows a fixed completion cost for each projected value.
-/

set_option autoImplicit false

namespace GeoLabel

open Finset MatrixLabel Real

noncomputable section

structure Sites where
  len : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  last : d < len

namespace Sites

def slot (s : Sites) (r : Fin 4) :=
  if r = 0 then s.a else if r = 1 then s.b else if r = 2 then s.c else s.d

theorem valid (s : Sites) (r : Fin 4) : s.slot r < s.len := by
  have := s.ab
  have := s.bc
  have := s.cd
  have := s.last
  unfold slot
  split_ifs <;> omega

theorem in_slots {s : Sites} {z : ℕ} (hz : z ∈ ({s.a,s.b,s.c,s.d} : Finset ℕ)) :
    ∃ r, s.slot r = z := by
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨3, h.symm⟩

/-- Any four distinct variables occurring in a word determine a valid
choice of sites, independently of their order in that word. -/
theorem of_distinct {κ : Type*} [DecidableEq κ] {S : Finset κ} {k : ℕ} {w : ℕ → κ}
    (hS : S.card = 4) (hw : S ⊆ (range k).image w) :
    ∃ s : Sites, k = s.len ∧ ∀ r, w (s.slot r) ∈ S := by
  let J := (range k).filter (fun j => w j ∈ S)
  have hsub : S ⊆ J.image w := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (hw hv)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hj, hv⟩)
  have h4 : 4 ≤ J.card := by
    rw [← hS]
    exact (card_le_card hsub).trans card_image_le
  let e : Fin 4 ↪o ℕ := J.orderEmbOfCardLe h4
  have he (r : Fin 4) : e r < k ∧ w (e r) ∈ S := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (J.orderEmbOfCardLe_mem h4 r)
    exact ⟨mem_range.mp h₁, h₂⟩
  let s : Sites := ⟨k, e 0, e 1, e 2, e 3, e.strictMono (by decide),
    e.strictMono (by decide), e.strictMono (by decide), (he 3).1⟩
  refine ⟨s, rfl, fun r => ?_⟩
  unfold slot
  split_ifs
  · exact (he 0).2
  · exact (he 1).2
  · exact (he 2).2
  · exact (he 3).2

variable {α κ : Type*} {P : α → Prop} {m : ℕ}

private theorem site_cost (hm : 16 ≤ m) (s : α → Sites)
    (hs : ∀ a, P a → (s a).len ≤ m^2) : Cost P s (m^15) := by
  have hb (a) (ha : P a) : (s a).len < m^3 := by
    have h := Nat.mul_le_mul_left (m^2) (show 2 ≤ m by omega)
    rw [show 3 = 2+1 by decide, pow_succ _ 2]
    have hp : 0 < m^2 := Nat.pow_pos (by omega)
    have := hs a ha
    omega
  have hc (r : Fin 4) : Cost P (fun a => (s a).slot r) (m^3) :=
    below_bound fun a ha => ((s a).valid r).trans (hb a ha)
  have h := (below_bound (v:=fun a => (s a).len) hb).pair
    ((hc 0).pair ((hc 1).pair ((hc 2).pair (hc 3))))
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add] at h
  apply h.determines
  intro a _ b _ he
  change ((s a).len, (s a).a, (s a).b, (s a).c, (s a).d) =
    ((s b).len, (s b).a, (s b).b, (s b).c, (s b).d) at he
  generalize s a = x at he ⊢
  generalize s b = y at he ⊢
  cases x
  cases y
  simp only [Prod.mk.injEq] at he
  simp only [Sites.mk.injEq]
  exact he

def Through (P : α → Prop) (L : α → ℕ) (v : α → ℕ → κ) (S : Finset κ) : Prop :=
  ∀ a, P a → ∃ s : Sites, L a = s.len ∧ ∀ r, v a (s.slot r) ∈ S

def Agrees (P : α → Prop) (v : α → ℕ → κ) (s : Sites) : Prop :=
  ∀ a, P a → ∀ b, P b → ∀ z ∈ ({s.a,s.b,s.c,s.d} : Finset ℕ), v a z = v b z

theorem fixed {β : Type*} {L : α → ℕ} {v : α → ℕ → κ}
    {S : Finset κ} {f : α → β} {R : ℝ}
    (hm : 16 ≤ m) (hL : ∀ a, P a → L a ≤ m^2) (hS : S.card ≤ 4)
    (ht : Through P L v S)
    (hf : ∀ Q : α → Prop, (∀ a, Q a → P a) → ∀ s : Sites, s.len ≤ m^2 →
      (∀ a, Q a → L a = s.len) → Agrees Q v s → Bits Q f R) :
    Bits P f (19 * logb 2 m + R) := by
  classical
  have hex (a) : ∃ s : Sites, P a → L a = s.len ∧ ∀ r, v a (s.slot r) ∈ S := by
    by_cases h : P a
    · obtain ⟨s, hs⟩ := ht a h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨⟨4,0,1,2,3,by decide,by decide,by decide,by decide⟩,
        fun ha => (h ha).elim⟩
  choose s hs using hex
  let t (a : α) (i : Fin 4) := v a ((s a).slot i)
  have hc : Cost P s (m^15) := site_cost hm s (fun a ha => (hs a ha).1 ▸ hL a ha)
  have hv : Cost P t (m^4) := by
    refine (Cost.power (v:=t) (m:=m) ?_).bound (by rw [Fintype.card_fin])
    exact fun i => ⟨S, by omega, fun a ha => (hs a ha).2 i⟩
  have hp := hc.pair hv
  rw [← pow_add] at hp
  have hp' : Bits P (fun a => (s a, t a)) (19 * logb 2 m) := by
    simpa using Bits.of_power (by omega : 1 ≤ m) hp
  apply hp'.branch
  rintro ⟨s₀, t₀⟩
  let Q (a : α) := P a ∧ (s a, t a) = (s₀, t₀)
  by_cases hx : ∃ a, Q a
  · have hl (a) (ha : Q a) : L a = s₀.len :=
      (hs a ha.1).1.trans (congrArg len (Prod.mk.inj ha.2).1)
    have he (a) (ha : Q a) (i) : v a (s₀.slot i) = t₀ i := by
      rw [← (Prod.mk.inj ha.2).1]
      exact congrFun (Prod.mk.inj ha.2).2 i
    obtain ⟨a, ha⟩ := hx
    apply hf Q (fun _ h => h.1) s₀ ((hl a ha) ▸ hL a ha.1) hl
    intro b hb c hc z hz
    obtain ⟨i, rfl⟩ := in_slots hz
    exact (he b hb i).trans (he c hc i).symm
  · exact ⟨0, ⟨∅, by simp, fun a ha => (hx ⟨a, ha⟩).elim⟩,
      by rw [Nat.cast_zero]; positivity⟩

#print axioms of_distinct
#print axioms fixed

end Sites

end
end GeoLabel
