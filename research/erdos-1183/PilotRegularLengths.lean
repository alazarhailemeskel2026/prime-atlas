import PilotRegularCluster
import PilotRegularSeparated

/-!
# The local length theorem for ordinary-level cells

When the projected endpoints lie in a common interval of length r, the
heavy lists in the separated representatives have spread at most
r+(b+1)r. Their count bounds the number of clusters. This proves the
local estimate 196·2^(3b)·r from the two overlap and weight assumptions,
without a restriction on how many partitions supplied the cells.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open WeightedPoset WeightedLevel LevelProduct
namespace Cells

variable {P : Type} [Fintype P] [PartialOrder P] {a : P → ℕ}
  {f : ℕ → Cell P} {S : Finset ℕ} {L : ℕ → Finset P} {b r : ℕ}

private theorem heavy_lists (h : Data a S f b) (hr : ∀ i ∈ S, len a (f i) ≤ r)
    (hl : ∀ i ∈ S, L i ⊆ (f i).H) (hw : Spread a f S L r) :
    ∃ L' R, Lists a f S L' R b (r+(b+1)*r) := by
  let R := univ.filter fun x : P => r < a x
  let L' := fun i => L i ∩ R
  have hsum (i : ℕ) (hi : i ∈ S) : mass a (L i) ≤ mass a (L' i) + (b+1)*r := by
    have hs : L i ⊆ L' i ∪ small a (f i) r := by
      intro x hx
      rcases lt_or_ge r (a x) with hx' | hx'
      · exact mem_union.mpr (.inl (mem_inter.mpr
          ⟨hx, mem_filter.mpr ⟨mem_univ _, hx'⟩⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hl i hi hx, hx'⟩))
    exact (mass_mono a hs).trans ((union_le a _ _).trans
      (Nat.add_le_add_left (h.light hi (hr i hi)).2 _))
  refine ⟨L', R, fun i hi => inter_subset_inter (hl i hi) (fun _ hx => hx),
    fun i hi => (h.light hi (hr i hi)).1, ?_⟩
  intro i hi j hj
  have h₁ : mass a (L' i) ≤ mass a (L i) := mass_mono a inter_subset_left
  have h₂ := hw i hi j hj
  have h₃ := hsum j hj
  omega

private theorem cluster_product (b r : ℕ) :
    4 * 2^b * (49*(b+1)^2*r) ≤ 196 * 2^(3*b) * r := by
  have hb : b+1 ≤ 2^b := Nat.lt_two_pow_self
  calc
    _ ≤ 4 * 2^b * (49*(2^b)^2*r) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)))
    _ = _ := by rw [Nat.mul_comm 3 b, pow_mul]; ring

/-- Local bound on total length. The input Spread property only
requires containment of the projected left endpoints. -/
theorem Data.local_bound (h : Data a S f b) (hr : ∀ i ∈ S, len a (f i) ≤ r)
    (hl : ∀ i ∈ S, L i ⊆ (f i).H) (hw : Spread a f S L r) :
    (∑ i ∈ S, len a (f i)) ≤ 196*2^(3*b)*r := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨i, hi⟩ := hne
  have hpos : 0 < r := (by decide : 0 < 2).trans_le ((h.moves i hi).trans (hr i hi))
  have hsize : r ≤ (b+1)*r := by rw [Nat.succ_mul]; omega
  let δ := 10*(b+1)*r
  have hd : r+(b+1)*r < δ := by
    unfold δ
    rw [Nat.mul_assoc]
    omega
  obtain ⟨W, hW, hsep, hsum⟩ :=
    greedy S (fun i => center a (f i)) (fun i => len a (f i))
      (δ := δ) (C := 49*(b+1)^2*r) (by omega)
      (fun _ ht hs => (h.restrict ht).cluster (fun j hj => hr j (ht hj)) hs)
  obtain ⟨L', R, hlist⟩ := heavy_lists (h.restrict hW)
    (fun j hj => hr j (hW hj)) (fun j hj => hl j (hW hj))
    (fun j hj k hk => hw j (hW hj) k (hW hk))
  have hsp : Spaced a f W δ :=
    spaced_of_gap hsep (fun j hj => (hr j (hW hj)).trans (by omega))
  have hc := representatives hd hsp hlist
  exact hsum.trans ((Nat.mul_le_mul_right _ (show W.card ≤ 4 * 2^b by omega)).trans
    (cluster_product b r))

#print axioms Data.local_bound
end Cells
end PilotRegular
