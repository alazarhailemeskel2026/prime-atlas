import LocalDeletionInitial

/-!
# Passing from incidence data to an assignment

One raw collection is indexed by an anchor letter, scale and matrix
class. Every record is a finite set of distinct letters. Removing the
anchor leaves a graph of intersecting records. A greedy coloring splits
that graph into classes, and removing the anchor can only increase the
deficiency count. No graph coloring, witness events or probabilities
appear in the final output.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker

open Scale

theorem count_sites {L : Type} (A : Finset L) (P : L → Prop) [DecidablePred P] :
    Family.count (fun i : ↥A => P i.val) = (A.filter P).card := by
  rw [count_filter_eq]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · exact fun i hi => mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro u hu
    exact ⟨⟨u,(mem_filter.mp hu).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩,rfl⟩

structure Raw (L : Type) (k : ℕ) where
  scale : ℕ
  stage : Fin (k+1)
  b : ℝ
  anchor : L
  I : Type
  [records : Fintype I]
  sites : I → Finset L
  colors : ℕ

attribute [instance] Raw.records

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] {k : ℕ}
  {a C : ℝ} {N : ℕ}

namespace Raw

variable (G : Raw L k)

def off (i : G.I) := (G.sites i).erase G.anchor

def deficient (m : L → Fin (k+1)) (A : Finset L) : Prop :=
  ((A.filter fun u => m u = G.stage).card : ℝ) < need G.scale

def poor (m : L → Fin (k+1)) : ℕ :=
  (univ.filter fun i => G.deficient m (G.sites i)).card

/-- Inputs for one matrix class through one prescribed anchor. -/
structure Input (N : ℕ) (a : ℝ) : Prop where
  large : N ≤ G.scale
  stage : (G.stage.val : ℝ) ≤ (994/1000) * Real.logb 2 G.scale
  length : ∀ i, a * G.scale ≤ (G.off i).card
  base : a * G.scale ≤ G.b
  colors_pos : 0 < G.colors
  colors : (G.colors : ℝ) ≤ Real.exp (G.b / 4)
  count : (Fintype.card G.I : ℝ) ≤ Real.exp (G.b + error G.scale)
  degree : ∀ i, (∑ v ∈ G.off i, (univ.filter fun j => j ≠ i ∧ v ∈ G.off j).card) < G.colors

def fibre (f : G.I → Fin G.colors) (c : Fin G.colors) : Finset G.I :=
  univ.filter fun i => f i = c

def split (f : G.I → Fin G.colors) : Cluster L k where
  scale := G.scale
  stage := G.stage
  b := G.b
  Color := Fin G.colors
  Index c := ↥(G.fibre f c)
  sites _ i := G.off i.val

omit [Fintype L] [DecidableEq L] in
theorem sum_fibres (f : G.I → Fin G.colors) :
    (∑ c, ((G.fibre f c).card : ℝ)) = Fintype.card G.I := by
  have h : (univ : Finset G.I).card = ∑ c, (G.fibre f c).card :=
    card_eq_sum_card_fiberwise (f := f) fun _ _ => mem_univ _
  rw [card_univ] at h
  rw [← Nat.cast_sum, h]

variable {G}

omit [Fintype L] in
theorem Input.split (h : G.Input N a) :
    ∃ f : G.I → Fin G.colors, (G.split f).Input N a := by
  obtain ⟨f,hf⟩ := Partition.separate h.colors_pos G.off h.degree
  refine ⟨f,h.large,h.stage,?_,fun _ j => h.length j.val,h.base,?_,?_⟩
  · intro c i j u hi hj
    have he : f i.val = f j.val :=
      (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
    by_contra hne
    exact Finset.disjoint_left.mp (hf i.val j.val (fun hh => hne (Subtype.ext hh)) he) hi hj
  · simpa only [Raw.split,Fintype.card_fin] using h.colors
  · simpa only [Raw.split,Fintype.card_coe, G.sum_fibres f] using h.count

omit [Fintype L] in
theorem poor_le_weak (f : G.I → Fin G.colors) (m : L → Fin (k+1)) :
    (G.poor m : ℝ) ≤ (G.split f).weak m := by
  let A := univ.filter fun i => G.deficient m (G.off i)
  have hsub : (univ.filter fun i => G.deficient m (G.sites i)) ⊆ A := by
    intro i hi
    have hw := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hc : ((G.off i).filter fun u => m u = G.stage).card ≤
        ((G.sites i).filter fun u => m u = G.stage).card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    exact lt_of_le_of_lt (Nat.cast_le.mpr hc) hw
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans_eq ?_
  have hf : A.card = ∑ c, (A.filter fun i => f i = c).card :=
    card_eq_sum_card_fiberwise (f := f) fun _ _ => mem_univ _
  rw [hf, Nat.cast_sum]
  unfold Cluster.weak
  refine sum_congr rfl ?_
  intro c _
  change ((A.filter fun i => f i = c).card : ℝ) =
    (Family.count (fun i : ↥(G.fibre f c) =>
      (Family.count (fun u : ↥(G.off i.val) => m u.val = G.stage) : ℝ) < need G.scale) : ℝ)
  simp_rw [count_sites _ (fun u => m u = G.stage)]
  change ((A.filter fun i => f i = c).card : ℝ) =
    (Family.count (fun i : ↥(G.fibre f c) => G.deficient m (G.off i.val)) : ℝ)
  rw [count_sites (G.fibre f c) (fun i => G.deficient m (G.off i))]
  congr 2
  ext i
  simp [A,fibre,deficient,and_comm]

/-- It suffices to bound incidences before splitting by color. -/
def Hits (X : H → Raw L k) (C : ℝ) : Prop :=
  ∀ u n, (((univ.filter fun j : Σ i, (X i).I => u ∈ (X j.1).off j.2).filter
    fun j => (X j.1).scale = n).card : ℝ) ≤ Real.exp (C * n)

omit [Fintype L] in
theorem Hits.split {X : H → Raw L k} (h : Hits X C)
    (f : ∀ i, (X i).I → Fin (X i).colors) :
    Through (fun i => (X i).split (f i)) C := by
  intro u n
  let π := fun j : Σ i, (X i).I =>
    (⟨j.1,f j.1 j.2⟩ : Σ i, Fin (X i).colors)
  let R := (univ.filter fun j : Σ i, (X i).I => u ∈ (X j.1).off j.2).filter
    fun j => (X j.1).scale = n
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_surjOn (s := R) π ?_)) (h u n)
  rintro ⟨i,c⟩ hj
  obtain ⟨hi,hn⟩ := mem_filter.mp hj
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  have he : f i j.val = c := (mem_filter.mp j.property).2
  exact ⟨⟨i,j.val⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,hn⟩,by simp [π,he]⟩

end Raw
end Marker
end LocalDeletion
end

/-!
# Uniform initial marker bound for the unsplit records

All input counts refer to the given finite collections. The per-record
degree input is a sum of incidences through the anchor and each other
letter. Each site count in the conclusion includes the anchor.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker

/-- The designated exponent written in base two. The input b is in
natural logarithms, so b / log 2 is the paper's B. -/
theorem threshold_binary (b x : ℝ) :
    Real.exp (b - Scale.loss x) =
      (2:ℝ) ^ (b / Real.log 2 - x ^ (997/1000:ℝ)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_sub,
    mul_div_cancel₀ _ Scale.log_two.ne',Scale.loss]

/-- Uniform marker assignment, with all count and threshold conventions
explicit. Inputs concern the supplied rows, collections and their
incidences. The construction of the labels giving those counts is
separate. -/
def Markable (β a C : ℝ) (N : ℕ) : Prop :=
  ∀ {L W D H : Type} [Fintype L] [DecidableEq L] [Fintype W] [Fintype D]
      [Fintype H] {k : ℕ} (A : W → Line L) (B : D → Line L) (X : H → Raw L k),
    Lines A N a C id → Lines B N a C Scale.light →
    (∀ i, (X i).Input N a) → Raw.Hits X C →
    ∃ m : L → Fin (k+1),
      (∀ i, (((A i).sites.filter fun u => ⊥ < m u).card : ℝ) ≤ (A i).sites.card * β) ∧
      (∀ i, (((B i).sites.filter fun u => ⊥ < m u).card : ℝ) ≤ (B i).sites.card * β) ∧
      ∀ i, ((X i).poor m : ℝ) ≤ (2:ℝ) ^
        ((X i).b / Real.log 2 - ((X i).scale:ℝ) ^ (997/1000:ℝ))

theorem Admits.markable {β a C : ℝ} {N : ℕ} (h : Admits β a C N) : Markable β a C N := by
  intro L W D H _ _ _ _ _ k A B X hA hB hX hth
  let f := fun i => Classical.choose (hX i).split
  let G := fun i => (X i).split (f i)
  have hG (i) : (G i).Input N a := Classical.choose_spec (hX i).split
  obtain ⟨m,hu,hv,hw⟩ := h A B G hA hB hG (hth.split f)
  refine ⟨m,?_,?_,?_⟩
  · intro i
    simpa only [Line.active, count_sites _ (fun u => ⊥ < m u)] using hu i
  · intro i
    simpa only [Line.active, count_sites _ (fun u => ⊥ < m u)] using hv i
  · intro i
    rw [← threshold_binary]
    exact (Raw.poor_le_weak (f i) m).trans (hw i)

/-- Section 14, initial markers, after the geometric incidence estimates.
The cutoff is independent of the sizes of all finite alphabets. -/
theorem markers {β a C : ℝ} (hb : 0 < β) (ha : 0 < a) (hc : 0 ≤ C) :
    ∃ N : ℕ, Markable β a C N := by
  obtain ⟨N,hN⟩ := initial_markers hb ha hc
  exact ⟨N,hN.markable⟩

#print axioms markers

end Marker
end LocalDeletion
end
