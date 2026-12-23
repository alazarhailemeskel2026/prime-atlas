import SentinelGridSelection
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

/-!
# Enumerating all frequency tests through one input

A finite collection of slow records carries sets of letters and a
scale. Projecting a letter gives its grid input at that scale. We test
every subset of the prescribed size among the projected letters of a
record. This removes duplicates from orderings, realizations, lengths
and steps. Counting through a grid input first completes its letter
and then uses the through-one-letter bound on slow records.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset
open scoped Classical

structure Grid where
  ell : ℕ → ℕ
  h : ℕ → ℕ
  t : ℕ → ℕ

structure Table (W L V : Type) where
  scale : W → ℕ
  letters : W → Finset L
  key : ℕ → L → V

variable {W L V : Type} {q : V → ℕ} {m : ℕ} {v : V}

namespace Table
variable (A : Table W L V) (p : Grid)

def keys (w : W) := (A.letters w).image (A.key (A.scale w))

def batch (w : W) : Finset (Test V) :=
  let n := A.scale w
  ((A.keys w).powersetCard (p.t n)).image (fun s => (⟨n,p.ell n,p.h n,s⟩ : Test V))

theorem batch_count {w : W} (hl : (A.letters w).card ≤ A.scale w) :
    (A.batch p w).card ≤ A.scale w ^ p.t (A.scale w) := by
  refine card_image_le.trans ?_
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_image_le.trans hl) _)

theorem batch_shape {w : W} {T : Test V} (ht : T ∈ A.batch p w) :
    T.m = A.scale w ∧ T.sites ⊆ A.keys w := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  exact ⟨rfl,(mem_powersetCard.mp hs).1⟩

structure Ready (q : V → ℕ) : Prop where
  large : ∀ w, 4096 ≤ A.scale w
  length : ∀ w, (A.letters w).card ≤ A.scale w
  bins : ∀ w, 1 ≤ p.h (A.scale w)
  reach : ∀ w, ∀ v ∈ A.keys w, A.scale w ≤ p.ell (A.scale w) + q v
  enough : ∀ w, A.scale w ≤ 8 * (p.h (A.scale w) * p.t (A.scale w))
  few : ∀ w, 1000 * p.t (A.scale w) ≤ A.scale w

variable [Fintype W]

def tests : Finset (Test V) := univ.biUnion (A.batch p)

theorem valid (ha : A.Ready p q) : ∀ T ∈ A.tests p, T.Valid q := by
  intro T hT
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hT
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hw
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
  refine ⟨ha.large w,ha.bins w,fun v hv => ha.reach w v (hsub hv),?_,?_⟩
  · change A.scale w ≤ 8 * (p.h (A.scale w) * s.card)
    rw [hcard]
    exact ha.enough w
  · change 1000 * s.card ≤ A.scale w
    rw [hcard]
    exact ha.few w

variable [DecidableEq L]

def through (u : L) (m : ℕ) :=
  (univ.filter (fun w => u ∈ A.letters w)).filter (fun w => A.scale w = m)

def completions (v : V) (m : ℕ) :=
  ((univ.filter (fun w => A.scale w = m)).biUnion A.letters).filter
    (fun u => A.key m u = v)

theorem completion_of_key {w : W} (hm : A.scale w = m) (hv : v ∈ A.keys w) :
    ∃ u ∈ A.completions v m, w ∈ A.through u m := by
  obtain ⟨u,hu,hkey⟩ := mem_image.mp hv
  rw [hm] at hkey
  exact ⟨u,mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨w,mem_filter.mpr ⟨mem_univ _,hm⟩,hu⟩,hkey⟩,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,hm⟩⟩

def Budget : Prop :=
  ∀ m, (∃ w, A.scale w = m) → ∀ v, ∃ B : ℕ,
    (∀ u, (A.through u m).card ≤ B) ∧
      (A.completions v m).card * B * m^(p.t m) ≤ 2^(m/1000)

theorem sparse [DecidableEq V] (ha : A.Ready p q) (hb : A.Budget p) : Sparse (A.tests p) := by
  intro v m
  let G := ((A.tests p).filter (fun T => v ∈ T.sites)).filter (fun T => T.m = m)
  let D := (A.completions v m).biUnion (fun u => A.through u m)
  have hd (w : W) (hw : w ∈ D) : A.scale w = m := by
    obtain ⟨_,_,hw⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hw).2
  have hsub : G ⊆ D.biUnion (A.batch p) := by
    intro T ht
    obtain ⟨ht,hm⟩ := mem_filter.mp ht
    obtain ⟨ht,hv⟩ := mem_filter.mp ht
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp ht
    obtain ⟨hn,hs⟩ := A.batch_shape p hw
    exact mem_biUnion.mpr ⟨w,
      mem_biUnion.mpr (A.completion_of_key (hn.symm.trans hm) (hs hv)),hw⟩
  rcases D.eq_empty_or_nonempty with hz|⟨w,hw⟩
  · exact (card_le_card hsub).trans (by simp [hz])
  obtain ⟨B,hcnt,hmul⟩ := hb m ⟨w,hd w hw⟩ v
  have hc : D.card ≤ (A.completions v m).card * B :=
    card_biUnion_le_card_mul _ _ _ (fun u _ => hcnt u)
  refine (card_le_card hsub).trans (le_trans ?_ hmul)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  apply card_biUnion_le_card_mul
  intro i hi
  have hh := A.batch_count p (ha.length i)
  rw [hd i hi] at hh
  exact hh

theorem choice (ha : A.Ready p q) (hb : A.Budget p) [Fintype V] [DecidableEq V] :
    ∃ X : Draw q, Good (A.tests p) X :=
  simultaneous (A.sparse p ha hb) (A.valid p ha)

end Table

#print axioms Table.batch_count
#print axioms Table.valid
#print axioms Table.completion_of_key
#print axioms Table.sparse
#print axioms Table.choice

end SentinelGrid
