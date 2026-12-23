import LabelPrefixCoords

/-!
# Rank classes, anchor incidence and truncation

The selection predicate and the allowed positions depend only on the
slow record. Every observation is retained with its full set of allowed
anchors, including ineligible sites. Taking a prefix therefore preserves
the anchor and preserves the prescribed class, regardless of which
realizing progression represents the prefix.
-/

set_option autoImplicit false
open Finset Erdos1183.CubicLabel
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V W X : Type} {N : ℕ} {K : Keys L V N} {F : Family K W X}

structure Group (F : Family K W X) where
  select : W → Prop
  allowed : W → Finset L
  nonempty : ∀ w, select w → ∃ z < F.len w, F.letter w z ∈ allowed w

namespace Group

variable (G : Group F) {i j z : ℕ} {v : V}

def placed (w : W) := (range (F.len w)).filter fun z => F.letter w z ∈ G.allowed w

theorem mem_placed {w : W} :
    z ∈ G.placed w ↔ z < F.len w ∧ F.letter w z ∈ G.allowed w := by
  simp [placed]

def Short (m : ℕ) := ∀ w, G.select w → F.len w ≤ m

def Slow (w : W) (u : L) : Prop :=
  G.select w ∧ ∃ z ∈ G.placed w, F.letter w z = u

def initial [Fintype W] (u : L) := univ.filter fun w => G.Slow w u

variable [Fintype X]

def R (i : ℕ) := univ.filter fun w : F.Record i => G.select (F.root w)

def anchor (w : F.Record i) : Finset V :=
  (G.placed (F.root w)).image (F.value w)

def sites (eligible : V → Prop) (w : F.Record i) : Finset V := (G.anchor w).filter eligible

def through (i : ℕ) (v : V) := (G.R i).filter fun w => v ∈ G.anchor w

@[simp] theorem mem_R {w : F.Record i} : w ∈ G.R i ↔ G.select (F.root w) := by
  simp [R]

theorem mem_anchor {w : F.Record i} :
    v ∈ G.anchor w ↔ ∃ z ∈ G.placed (F.root w), F.value w z = v := mem_image

theorem mem_through {w : F.Record i} :
    w ∈ G.through i v ↔ w ∈ G.R i ∧ v ∈ G.anchor w := mem_filter

theorem mem_sites {w : F.Record i} {eligible : V → Prop} :
    v ∈ G.sites eligible w ↔ v ∈ G.anchor w ∧ eligible v := mem_filter

theorem sites_sub (eligible : V → Prop) (w : F.Record i) : G.sites eligible w ⊆ G.anchor w :=
  filter_subset _ _

theorem used (w : F.Record i) (hw : w ∈ G.R i) : (G.anchor w).Nonempty := by
  obtain ⟨z,hz,h⟩ := G.nonempty _ (G.mem_R.mp hw)
  exact ⟨_,G.mem_anchor.mpr ⟨z,G.mem_placed.mpr ⟨hz,h⟩,rfl⟩⟩

theorem size {m : ℕ} (hs : G.Short m) (w : F.Record i) (hw : w ∈ G.R i) :
    (G.anchor w).card ≤ m := by
  refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
  rw [card_range]
  exact hs _ (G.mem_R.mp hw)

theorem root_slow {w : F.Record i} (hw : w ∈ G.through i v) :
    G.Slow (F.root w) (K.forget v) := by
  obtain ⟨h,hv⟩ := G.mem_through.mp hw
  obtain ⟨z,hz,rfl⟩ := G.mem_anchor.mp hv
  exact ⟨G.mem_R.mp h,z,hz,(F.forget_value _ (G.mem_placed.mp hz).1).symm⟩

theorem root_initial [Fintype W] {w : F.Record i} (hw : w ∈ G.through i v) :
    F.root w ∈ G.initial (K.forget v) :=
  mem_filter.mpr ⟨mem_univ _,G.root_slow hw⟩

theorem first_count [Fintype W] (v : V) :
    (G.through 0 v).card ≤ (G.initial (K.forget v)).card :=
  card_le_card_of_injOn _ (fun _ hw => G.root_initial hw) F.zero_inj.injOn

theorem cut_mem (j : ℕ) {w : F.Record i} (hw : w ∈ G.R i) : F.cut j w ∈ G.R j := by
  rw [G.mem_R,F.root_cut]
  exact G.mem_R.mp hw

theorem anchor_cut (hj : j ≤ i) (w : F.Record i) :
    G.anchor (F.cut j w) = (G.anchor w).image (K.lower j i) := by
  unfold anchor
  rw [F.root_cut,image_image]
  refine image_congr fun z hz => ?_
  exact (F.lower_value hj w (G.mem_placed.mp hz).1).symm

theorem cut_through (hj : j ≤ i) {w : F.Record i} (hw : w ∈ G.through i v) :
    F.cut j w ∈ G.through j (K.lower j i v) := by
  obtain ⟨h,hv⟩ := G.mem_through.mp hw
  refine G.mem_through.mpr ⟨G.cut_mem _ h,?_⟩
  rw [G.anchor_cut hj]
  exact mem_image_of_mem _ hv

/-- For words with distinct slow letters, all realizations over a single
slow word containing the same full letter have it at the same index. -/
theorem same_anchor (h : F.Distinct) {w w' : F.Record i}
    (hr : F.root w = F.root w') (hv' : v ∈ G.anchor w')
    (hz : z < F.len (F.root w)) (he : F.value w z = v) :
    F.value w' z = v := by
  obtain ⟨t,ht,htv⟩ := G.mem_anchor.mp hv'
  have ht' := (G.mem_placed.mp ht).1
  have heq : F.letter (F.root w) z = F.letter (F.root w) t := by
    rw [← F.forget_value _ hz,he,← htv,F.forget_value _ ht',hr]
  have hzt := h _ (mem_range.mpr hz) (mem_range.mpr (by rwa [hr])) heq
  rwa [hzt]

theorem project_inj (h : F.Distinct) (w : F.Record i) :
    Set.InjOn K.forget (↑(G.anchor w) : Set V) := by
  intro a ha b hb he
  obtain ⟨z,hz,rfl⟩ := G.mem_anchor.mp ha
  obtain ⟨t,ht,rfl⟩ := G.mem_anchor.mp hb
  have hz' := (G.mem_placed.mp hz).1
  have ht' := (G.mem_placed.mp ht).1
  rw [F.forget_value w hz',F.forget_value w ht'] at he
  exact congrArg _ (h _ (mem_range.mpr hz') (mem_range.mpr ht') he)

theorem lower_inj (h : F.Distinct) (j : ℕ) (w : F.Record i) :
    Set.InjOn (K.lower j i) (↑(G.anchor w) : Set V) := by
  intro a ha b hb he
  apply G.project_inj h w ha hb
  simpa only [K.forget_lower] using congrArg K.forget he

#print axioms first_count
#print axioms cut_through
#print axioms lower_inj
end Group
end LabelPrefix
