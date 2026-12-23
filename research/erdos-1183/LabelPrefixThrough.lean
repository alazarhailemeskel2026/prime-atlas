import LabelPrefixGroup
import GeoLabelSites

/-!
# Incidence on the set of positional observations

The full-word hit set keeps a record once even when it contains a
prescribed letter repeatedly. Four distinct observed labels suffice
to choose four ordered positions. If a second label is determined by
the first at tested coordinates, these positions use at most four
prescribed labels in the second alphabet as well.
-/

set_option autoImplicit false
open Finset GeoLabel
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {α β γ : Type} {P : α → Prop} {l : α → ℕ}

theorem through_other {g : α → ℕ → β} {f : α → ℕ → γ}
    {T : Finset β} (ht : T.card = 4)
    (hs : ∀ a, P a → T ⊆ (range (l a)).image (g a))
    (h : ∀ a, P a → ∀ z < l a, ∀ b, P b → ∀ t < l b, g a z = g b t → f a z = f b t) :
    ∃ U : Finset γ, U.card ≤ 4 ∧ Sites.Through P l f U := by
  by_cases he : ∃ a, P a
  · obtain ⟨a,ha⟩ := he
    have pick (b : ↥T) : ∃ z ∈ range (l a), g a z = b.val :=
      mem_image.mp (hs a ha b.property)
    choose z hz hval using pick
    refine ⟨T.attach.image (fun b => f a (z b)),card_image_le.trans ?_,?_⟩
    · rw [card_attach,ht]
    intro b hb
    obtain ⟨s,hl,hw⟩ := Sites.of_distinct ht (hs b hb)
    refine ⟨s,hl,fun r => ?_⟩
    let q : ↥T := ⟨_,hw r⟩
    refine mem_image.mpr ⟨q,mem_attach _ _,?_⟩
    exact h a ha (z q) (mem_range.mp (hz q)) b hb _ (by rw [hl]; exact s.valid r) (hval q)
  · exact ⟨∅,by simp,fun a ha => (he ⟨a,ha⟩).elim⟩

variable {L V W X : Type} {N : ℕ} {K : Keys L V N} {F : Family K W X}
  [Fintype X] {i : ℕ}

namespace Family
variable (F)

def length (w : F.Record i) := F.len (F.root w)

def hits (D : W → Prop) (i : ℕ) (g : V → β) (T : Finset β) :=
  univ.filter fun w : F.Record i => D (F.root w) ∧
    T ⊆ (range (F.length w)).image (fun z => g (F.value w z))

theorem hits_ok {D : W → Prop} {g : V → β} {T : Finset β} {w : F.Record i}
    (h : w ∈ F.hits D i g T) : D (F.root w) := (mem_filter.mp h).2.1

theorem through {D : W → Prop} {g : V → β} {T : Finset β} (ht : T.card = 4)
    {f : F.Record i → ℕ → γ}
    (h : ∀ a z, z < F.length a → ∀ b t, t < F.length b →
      g (F.value a z) = g (F.value b t) → f a z = f b t) :
    ∃ U : Finset γ, U.card ≤ 4 ∧ Sites.Through (fun w => w ∈ F.hits D i g T)
      F.length f U :=
  through_other (g := fun w z => g (F.value w z)) ht
    (fun _ hw => (mem_filter.mp hw).2.2) (fun a _ z hz b _ t ht' => h a z hz b t ht')

end Family

namespace Group
variable (G : Group F)

theorem hits_sub (i : ℕ) (g : V → β) (T : Finset β) :
    (G.R i).filter (fun w => T ⊆ (G.anchor w).image g) ⊆
      F.hits G.select i g T := by
  intro w hw
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨mem_univ _,G.mem_R.mp h₁,?_⟩
  intro b hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (h₂ hb)
  obtain ⟨z,hz,rfl⟩ := G.mem_anchor.mp hv
  exact mem_image.mpr ⟨z,mem_range.mpr (G.mem_placed.mp hz).1,rfl⟩

theorem full_sub (i : ℕ) (T : Finset V) :
    (G.R i).filter (fun w => T ⊆ G.anchor w) ⊆ F.hits G.select i id T := by
  simpa using G.hits_sub i id T

#print axioms hits_sub
end Group
end LabelPrefix
