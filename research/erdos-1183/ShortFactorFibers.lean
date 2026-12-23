import ShortFactorRows
import ShortFactorActive

/-!
# Fiber sizes for records of ordinary ideals

A record stores the initial segment on each covering chain. After
projection, varying coordinate i can insert some points and remove
others. For the different choices of i, all the sets of possible
insertions are pairwise cross-incomparable chains. The same holds
for removals. Their two truncated sums bound the truncated fiber
sizes of every row, including projections onto proper subsets.
-/

set_option autoImplicit false
namespace ShortFactor
namespace Records
open Finset WeightedPoset WeightedLevel LevelProduct LevelProduct.Chains Rows
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] {w t T L b : ℕ}
variable {g : Cover P w} {S : Finset (Fin w)} {i j : Fin w}
variable {x y : Fin w → Finset P}

def full (g : Cover P w) (t : ℕ) : Finset (Fin w → Finset P) :=
  (level P t).image fun I i => g.C i ∩ I

def shown (g : Cover P w) (t : ℕ) (S : Finset (Fin w)) := rows (full g t) S

theorem full_card (g : Cover P w) (t : ℕ) : (full g t).card = (level P t).card := by
  apply card_image_of_injOn
  intro I _ J _ he
  ext x
  obtain ⟨i,hi⟩ := g.covers x
  have h : g.C i ∩ I = g.C i ∩ J := congrFun he i
  exact ⟨fun hx => (mem_inter.mp (h ▸ mem_inter.mpr ⟨hi,hx⟩ : x ∈ g.C i ∩ J)).2,
    fun hx => (mem_inter.mp (h.symm ▸ mem_inter.mpr ⟨hi,hx⟩ : x ∈ g.C i ∩ I)).2⟩

theorem full_range (g : Cover P w) (h : Bounds P T L b) (t : ℕ) (i : Fin w) :
    ((full g t).image fun x => x i).card ≤ 1 + w*(b-1) := by
  rw [full,image_image]
  exact cut_card g h t (g.chain i)

private theorem witness (hx : x ∈ shown g t S) :
    ∃ I ∈ level P t, ∀ i ∈ S, x i = g.C i ∩ I := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hz
  exact ⟨I,hi,fun _ h => mask_at h⟩

private theorem inside (hx : x ∈ shown g t S) (hi : i ∈ S) : x i ⊆ g.C i := by
  obtain ⟨I,_,he⟩ := witness hx
  rw [he i hi]
  exact inter_subset_left

private theorem nested (hx : x ∈ shown g t S) (hy : y ∈ shown g t S) (hi : i ∈ S) :
    x i ⊆ y i ∨ y i ⊆ x i := by
  obtain ⟨I,hI,hx⟩ := witness hx
  obtain ⟨J,hJ,hy⟩ := witness hy
  rw [hx i hi,hy i hi]
  exact ShortFactor.comparable (g.chain i) (mem_ideals.mp (mem_level.mp hI).1)
    (mem_ideals.mp (mem_level.mp hJ).1)

private theorem cross (hx : x ∈ shown g t S) (hy : y ∈ shown g t S)
    (hi : i ∈ S) (hj : j ∈ S) : Parallel (x i \ y i) (y j \ x j) := by
  obtain ⟨I,hI,hx⟩ := witness hx
  obtain ⟨J,hJ,hy⟩ := witness hy
  rw [hx i hi,hy i hi,hy j hj,hx j hj]
  apply (differences (mem_ideals.mp (mem_level.mp hI).1)
    (mem_ideals.mp (mem_level.mp hJ).1)).mono
  · intro p hp
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    obtain ⟨hc,ha⟩ := mem_inter.mp hp
    exact mem_sdiff.mpr ⟨ha,fun h => hq (mem_inter.mpr ⟨hc,h⟩)⟩
  · intro p hp
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    obtain ⟨hc,ha⟩ := mem_inter.mp hp
    exact mem_sdiff.mpr ⟨ha,fun h => hq (mem_inter.mpr ⟨hc,h⟩)⟩

def moves (F : Finset (Fin w → Finset P)) (x : Fin w → Finset P) (up : Bool)
    (i : Fin w) : Finset P :=
  (fiber F i x).biUnion fun z => if up then z i \ x i else x i \ z i

private theorem moves_chain (hx : x ∈ shown g t S) (up : Bool) (hi : i ∈ S) :
    Chain (moves (shown g t S) x up i) := by
  have hsub : moves (shown g t S) x up i ⊆ g.C i := by
    intro p hp
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
    cases up
    · exact inside hx hi (mem_sdiff.mp hp).1
    · exact inside (mem_fiber.mp hz).1 hi (mem_sdiff.mp hp).1
  exact fun p hp q hq => g.chain i p (hsub hp) q (hsub hq)

private theorem moves_parallel (up : Bool) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    Parallel (moves (shown g t S) x up i) (moves (shown g t S) x up j) := by
  intro p hp q hq
  obtain ⟨u,hu,hp⟩ := mem_biUnion.mp hp
  obtain ⟨v,hv,hq⟩ := mem_biUnion.mp hq
  obtain ⟨hu,hu'⟩ := mem_fiber.mp hu
  obtain ⟨hv,hv'⟩ := mem_fiber.mp hv
  have hui : v i = x i := agree hne hv'
  have hvj : u j = x j := agree hne.symm hu'
  cases up
  · change p ∈ x i \ u i at hp
    change q ∈ x j \ v j at hq
    rw [← hui] at hp
    rw [← hvj] at hq
    exact cross hv hu hi hj hp hq
  · change p ∈ u i \ x i at hp
    change q ∈ v j \ x j at hq
    rw [← hui] at hp
    rw [← hvj] at hq
    exact cross hu hv hi hj hp hq

private theorem fiber_size (hi : i ∈ S) :
    (fiber (shown g t S) i x).card ≤
      (moves (shown g t S) x true i).card + (moves (shown g t S) x false i).card + 1 := by
  rw [← fiber_card]
  apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) 1)
  apply nested_card
  · intro A ha B hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact nested (mem_fiber.mp hu).1 (mem_fiber.mp hv).1 hi
  · intro A ha B hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    intro p hp
    obtain ⟨hu',hv'⟩ := mem_sdiff.mp hp
    by_cases h : p ∈ x i
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨h,hv'⟩⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨hu',h⟩⟩)

/-- Sum the truncated fibers for any projection and any of its rows. -/
theorem fibers (h : Bounds P T L b) (hx : x ∈ shown g t S) :
    (∑ i ∈ S, min (fiber (shown g t S) i x).card (L+1)) ≤ S.card + 2*T := by
  let d := fun u i => min (moves (shown g t S) x u i).card L
  have hd (u : Bool) : (∑ i ∈ S, d u i) ≤ T :=
    h.on_finset S (moves (shown g t S) x u) (fun _ hi => moves_chain hx u hi)
      (fun _ hi _ hj hne => moves_parallel u hi hj hne)
  calc
    _ ≤ ∑ i ∈ S, (1 + d true i + d false i) := by
      apply sum_le_sum
      intro i hi
      have hh := fiber_size (g := g) (t := t) (x := x) hi
      unfold d
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      have := hd true
      have := hd false
      omega

#print axioms full_card
#print axioms fibers
end
end Records
end ShortFactor
