import LevelProductCell
import LevelProductSupport

/-!
# Projection onto a moving factor

Restriction to a moving factor transports its active decisions into
the active set of the original level. When the persistent factor is
also active, arbitrary changes of its ideal stay between the original
level endpoints, even when the ordinary size changes. The formulas
work for both the central and the terminal product.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] {Q : Finset P}

section Nested
variable {V C : Finset ↥Q}

theorem spread_relative :
    spread C ∈ localIdeals (spread V) ↔ C ∈ localIdeals V := by
  rw [mem_local,mem_local]
  constructor
  · rintro ⟨hs,hd⟩
    refine ⟨spread_le.mp hs,?_⟩
    intro x y hx hy hxy
    exact (spread_at x).mp (hd ((spread_at x).mpr hx) ((spread_at y).mpr hy) hxy)
  · rintro ⟨hs,hd⟩
    refine ⟨spread_le.mpr hs,?_⟩
    intro x y hx hy hxy
    obtain ⟨hxq,hx'⟩ := mem_spread.mp hx
    obtain ⟨hyq,hy'⟩ := mem_spread.mp hy
    exact mem_spread.mpr ⟨hxq,hd hx' hy' hxy⟩

theorem spread_surj {I : Finset P} (hi : I ∈ localIdeals (spread V)) :
    ∃ C ∈ localIdeals V, spread C = I := by
  have he := spread_piece ((mem_local.mp hi).1.trans (spread_subset V))
  exact ⟨piece Q I,spread_relative.mp (by rw [he]; exact hi),he⟩

theorem J_spread (V : Finset ↥Q) : J (spread V) = J V := by
  rw [← local_card,← local_card]
  symm
  refine card_bij (fun I _ => spread I) (fun _ hi => spread_relative.mpr hi) ?_ ?_
  · intro I _ K _ he
    have h := congrArg (piece Q) he
    simpa only [piece_spread] using h
  · intro I hi
    obtain ⟨C,hc,he⟩ := spread_surj hi
    exact ⟨C,hc,he⟩

theorem supportZ_spread (a : P → ℕ) (V : Finset ↥Q) :
    supportZ a (spread V) = supportZ (fun p : Q => a p.val) V := by
  ext z
  rw [mem_supportZ,mem_supportZ]
  constructor
  · rintro ⟨I,hi,rfl⟩
    obtain ⟨C,hc,rfl⟩ := spread_surj hi
    exact ⟨C,hc,by rw [spread_mass]⟩
  · rintro ⟨C,hc,rfl⟩
    exact ⟨_,spread_relative.mpr hc,by rw [spread_mass]⟩

end Nested

namespace Factor
variable [Fintype P] {L R H I K : Finset P} {t : ℕ} (h : Factor L R H Q)
include h

/-- In a fixed product, the entire moving level stays on the original level. -/
theorem move_level (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q)
    {C : Finset ↥Q} (hc : C ∈ level Q K.card) :
    fill L I (spread C) ∈ level P (fill L I K).card := by
  obtain ⟨hd,he⟩ := mem_level.mp hc
  refine mem_level.mpr ⟨(mem_interval.mp (h.assemble hi (spread_local hd))).1,?_⟩
  rw [h.fill_card hi (spread_local hd),spread_card,he,h.fill_card hi hk]

theorem projection (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) :
    spread (U Q K.card) ⊆ U P (fill L I K).card ∩ Q := by
  intro x hx
  obtain ⟨hxq,hp⟩ := mem_spread.mp hx
  let p : Q := ⟨x,hxq⟩
  have he (C : Finset ↥Q) : x ∈ fill L I (spread C) ↔ p ∈ C :=
    (h.right_at hxq hi).trans (spread_at p)
  obtain ⟨hb,ha⟩ := mem_U.mp hp
  refine mem_inter.mpr ⟨mem_U.mpr ⟨?_,?_⟩,hxq⟩
  · obtain ⟨C,hc,hc'⟩ := mem_B.mp hb
    exact subset_B (h.move_level hi hk hc) ((he C).mpr hc')
  · intro hn
    apply ha
    apply mem_A.mpr
    intro C hc
    exact (he C).mp (A_subset (h.move_level hi hk hc) hn)

theorem moving_sub (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) :
    spread (U Q K.card) ⊆ U P (fill L I K).card :=
  (h.projection hi hk).trans inter_subset_left

theorem combined_active (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q)
    (hh : H ⊆ U P (fill L I K).card) :
    H ∪ spread (U Q K.card) ⊆ U P (fill L I K).card :=
  union_subset hh (h.moving_sub hi hk)

theorem projected_count (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q)
    (hh : H ⊆ U P (fill L I K).card) :
    J H * J (U Q K.card) ≤ J (U P (fill L I K).card) := by
  rw [← J_spread]
  exact J_mul_le (h.apart.mono Subset.rfl (spread_subset _)) hh (h.moving_sub hi hk)

/-- Vary the persistent assignment without losing the original rank interval. -/
theorem vary_interval (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q)
    (hh : H ⊆ U P (fill L I K).card) {T : Finset P} (ht : T ∈ localIdeals H) :
    fill L T K ∈ interval (A P (fill L I K).card) (B P (fill L I K).card) := by
  have hl : fill L I K ∈ level P (fill L I K).card :=
    mem_level.mpr ⟨(mem_interval.mp (h.assemble hi hk)).1,rfl⟩
  refine mem_interval.mpr ⟨(mem_interval.mp (h.assemble ht hk)).1,?_,?_⟩
  · intro x hx
    apply mem_fill.mpr
    rcases mem_fill.mp (A_subset hl hx) with hL | hI | hK
    · exact .inl hL
    · exact ((mem_U.mp (hh ((mem_local.mp hi).1 hI))).2 hx).elim
    · exact .inr (.inr hK)
  · intro x hx
    rcases mem_fill.mp hx with hL | hT | hK
    · exact subset_B hl (mem_fill.mpr (.inl hL))
    · exact (mem_U.mp (hh ((mem_local.mp ht).1 hT))).1
    · exact subset_B hl (mem_fill.mpr (.inr (.inr hK)))

theorem vary_rank (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q)
    (hh : H ⊆ U P (fill L I K).card) {T : Finset P} (ht : T ∈ localIdeals H)
    (a : P → ℕ) (s : ℤ) :
    rank s a (A P (fill L I K).card) ≤ rank s a (fill L T K) ∧
    rank s a (fill L T K) ≤
      rank s a (A P (fill L I K).card) + mass a (U P (fill L I K).card) := by
  obtain ⟨_,h₁,h₂⟩ := mem_interval.mp (h.vary_interval hi hk hh ht)
  have hm₁ := mass_mono a h₁
  have hm₂ := mass_mono a h₂
  have he := rank_gap a s U_gap (A_subset_B (fill L I K).card_le_univ)
  unfold rank at he ⊢
  omega

end Factor

namespace Cell
variable [Fintype P] {c : Cell P} {I K : Finset P}

theorem central_project (hi : I ∈ localIdeals c.H) (hk : K ∈ localIdeals c.Q₀)
    (ht : c.At (fill c.base I K).card) :
    c.H ∪ spread (U c.Q₀ K.card) ⊆ U P (fill c.base I K).card :=
  c.central_product.combined_active hi hk (H_active ht)

theorem terminal_project (hc : c.Terminal) (hi : I ∈ localIdeals c.H)
    (hk : K ∈ localIdeals c.Q) (ht : c.At (fill (A P c.lo) I K).card) :
    c.H ∪ spread (U c.Q K.card) ⊆ U P (fill (A P c.lo) I K).card :=
  (terminal_product hc).combined_active hi hk (H_active ht)

end Cell

#print axioms J_spread
#print axioms supportZ_spread
#print axioms Factor.projection
#print axioms Factor.projected_count
#print axioms Factor.vary_interval
#print axioms Factor.vary_rank
#print axioms Cell.central_project
#print axioms Cell.terminal_project

end LevelProduct
