import SumsetModerateContacts
import SumsetModerateStability
import LevelProductSpacing

/-!
# Continuing the original progression by persistent prefix weights

The selected atoms may have arbitrary positions in the persistent
order. After the last generator of the progression, add the prefix
weights just after their insertions in a linear extension. This
constructs exactly k+m support sums separated by at least g.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedPoset
open scoped Classical
noncomputable section
namespace SumsetModerate

variable {T X : Finset ℤ} {H : Candidate} {V : Finset H.carrier}
    {k d g : ℕ} {a : ℤ}

private def prefixWeight (H : Candidate) (e : H.carrier ≃ Fin (Fintype.card H.carrier))
    (x : H.carrier) := mass H.weight (initial e ((e x).val+1))

private theorem prefix_lower (H : Candidate) (e : H.carrier ≃ Fin (Fintype.card H.carrier))
    (x : H.carrier) : H.weight x ≤ prefixWeight H e x := by
  have hx : x ∈ initial e ((e x).val+1) := mem_initial.mpr (Nat.lt_succ_self _)
  simpa [mass, prefixWeight] using mass_mono H.weight (singleton_subset_iff.mpr hx)

private theorem prefix_step (H : Candidate) (e : H.carrier ≃ Fin (Fintype.card H.carrier))
    {x y : H.carrier} (h : (e x).val < (e y).val) :
    prefixWeight H e x + H.weight y ≤ prefixWeight H e y := by
  let U := initial e ((e x).val+1)
  have hnot : y ∉ U := fun hy => by have := mem_initial.mp hy; omega
  have hs : insert y U ⊆ initial e ((e y).val+1) := by
    refine insert_subset (mem_initial.mpr (Nat.lt_succ_self _)) ?_
    intro z hz
    exact mem_initial.mpr ((mem_initial.mp hz).trans_le (Nat.succ_le_succ h.le))
  have ht := mass_mono H.weight hs
  unfold mass at ht
  rw [sum_insert hnot, Nat.add_comm] at ht
  exact ht

theorem positive_points (hv : ∀ x ∈ V, g ≤ H.weight x) :
    ∃ X ⊆ supp H, Separated X g ∧ X.card = V.card ∧ ∀ x ∈ X, (g : ℤ) ≤ x := by
  obtain ⟨e, he⟩ := linear_extension H.carrier
  let f := fun x => (prefixWeight H e x : ℤ)
  have hs {x y : H.carrier} (hlt : (e x).val < (e y).val) :
      f x + (H.weight y : ℤ) ≤ f y := by
    unfold f
    exact_mod_cast prefix_step H e hlt
  have hi : Function.Injective f := by
    intro x y heq
    apply e.injective
    apply Fin.ext
    rcases lt_trichotomy (e x).val (e y).val with h | h | h
    · have := hs h
      have := H.positive y
      omega
    · exact h
    · have := hs h
      have := H.positive x
      omega
  refine ⟨V.image f, ?_, ?_, card_image_of_injective _ hi, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨_, initial_ideal he ((e x).val+1), rfl⟩, rfl⟩
  · intro u hu v hv' hlt
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv'
    rcases lt_trichotomy (e x).val (e y).val with h | h | h
    · exact (add_le_add le_rfl (Int.ofNat_le.mpr (hv y hy))).trans (hs h)
    · exact (hlt.ne (congrArg f (e.injective (Fin.ext h)))).elim
    · have := hs h
      omega
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact Int.ofNat_le.mpr ((hv x hx).trans (prefix_lower H e x))

theorem continue_run (ht : Run T k a d) (hk : 0 < k) (hg : 0 < g) (hd : g ≤ d)
    (hv : ∀ x ∈ V, g ≤ H.weight x) :
    ∃ X ⊆ maskSum T (supp H), Separated X g ∧ X.card = k+V.card := by
  obtain ⟨X,hx,hc,hs⟩ := run_separated ht hd
  obtain ⟨Y,hy,hs',hc',hl⟩ := positive_points hv
  have hn : X.Nonempty := card_pos.mp (hc.symm ▸ hk)
  let b := X.max' hn
  have hb : b ∈ X := X.max'_mem hn
  let Z := Y.image (b + ·)
  have hcross (x : ℤ) (hu : x ∈ X) (y : ℤ) (hv : y ∈ Z) : x+g ≤ y := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    exact add_le_add (le_max' X x hu) (hl z hz)
  have hdis : Disjoint X Z := disjoint_left.mpr fun x h₁ h₂ => by
    have := hcross x h₁ x h₂
    omega
  refine ⟨X ∪ Z, ?_, ?_, ?_⟩
  · refine union_subset (fun _ h => left_subset_sum T (supp_zero H) (hx h)) ?_
    intro z hz
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hz
    exact mem_maskSum.mpr ⟨b,hx hb,y,hy hy',rfl⟩
  · intro x h₁ y h₂ hlt
    rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
    · exact hs x h₁ y h₂ hlt
    · exact hcross _ h₁ _ h₂
    · have := hcross y h₂ x h₁
      omega
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h₂
      have := hs' u hu v hv (lt_of_add_lt_add_left hlt)
      omega
  · rw [card_union_of_disjoint hdis,hc]
    unfold Z
    rw [card_image_of_injective _ (fun _ _ he => add_left_cancel he),hc']

theorem Separated.spaced (h : Separated X g) : LevelProduct.Spaced X (g : ℝ) := by
  intro x hx y hy hlt
  have := h x hx y hy hlt
  exact_mod_cast (show (g : ℤ) ≤ y-x by omega)

#print axioms positive_points
#print axioms continue_run
#print axioms Separated.spaced
end SumsetModerate

/-!
## Separation at the product window scale

A greedy leftmost choice covers every selected point by a block
of length B. Counting points within a block gives the desired
number of B-separated translates. A second estimate applies
the spaced-support bound to a translated sum with a free factor.
-/

namespace SumsetModerate

variable {X W Y : Finset ℤ} {g B N M : ℕ} {κ : ℝ}

theorem coarse_subset (hx : Separated X g) (hg : 0 < g) (hB : 0 < B) :
    ∃ S ⊆ X, Separated S B ∧ (X.card : ℝ)*g ≤ S.card*((B : ℝ)+g) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hn : X.Nonempty
    · let x := X.min' hn
      have hm : x ∈ X := min'_mem X hn
      let D := X.filter (fun y => y < x+B)
      have hs : D ⊆ X := filter_subset _ _
      have hxd : x ∈ D := mem_filter.mpr ⟨hm,by omega⟩
      have he : X \ D ⊂ X :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hm)).2 hxd⟩
      have hs' : Separated (X \ D) g := fun _ h₁ _ h₂ hlt =>
        hx _ (sdiff_subset h₁) _ (sdiff_subset h₂) hlt
      obtain ⟨S,hsub,hS,hcard⟩ := ih _ he hs'
      have hge (y : ℤ) (hy : y ∈ S) : x+B ≤ y := by
        obtain ⟨hy,hd⟩ := mem_sdiff.mp (hsub hy)
        exact le_of_not_gt fun h => hd (mem_filter.mpr ⟨hy,h⟩)
      have hnot : x ∉ S := fun h => (mem_sdiff.mp (hsub h)).2 hxd
      refine ⟨insert x S, insert_subset hm (hsub.trans he.1), ?_, ?_⟩
      · intro u hu v hv hlt
        rcases mem_insert.mp hu with rfl | hu
        · exact hge _ ((mem_insert.mp hv).resolve_left hlt.ne.symm)
        rcases mem_insert.mp hv with rfl | hv
        · have := hge u hu
          omega
        exact hS _ hu _ hv hlt
      · have hc := hx.spaced.interval (Nat.cast_pos.mpr hg) hs x ((x : ℝ)+B)
          (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by
            intro y hy
            have hl : x ≤ y := min'_le _ _ (hs hy)
            have hu := (mem_filter.mp hy).2
            exact ⟨by exact_mod_cast hl, by exact_mod_cast hu.le⟩)
        have hcard' : (X.card : ℝ) = (X \ D).card + (D.card : ℝ) := by
          exact_mod_cast (show X.card = (X \ D).card + D.card by
            rw [card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)])
        rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, hcard']
        linarith only [hc,hcard]
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,Subset.rfl,fun _ hx => (notMem_empty _ hx).elim,by simp⟩

theorem Separated.translate (hx : Separated X g) (c : ℤ)
    (hw : ∀ x ∈ X, c+x ∈ W) : ∃ Y ⊆ W, Separated Y g ∧ Y.card = X.card := by
  refine ⟨X.image (c+·), ?_, ?_, card_image_of_injective _ (fun _ _ h => add_left_cancel h)⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hw x hx
  intro x h₁ y h₂ hlt
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h₂
  have := hx _ hu _ hv (lt_of_add_lt_add_left hlt)
  omega

theorem separated_scale (hx : Separated X g) (hg : 0 < g) (hB : 0 < B)
    (hκ : 2*κ*N ≤ 1) (hk : 1 ≤ κ*X.card)
    (hu : (B : ℝ) ≤ κ*g*X.card) :
    ∃ S ⊆ X, Separated S B ∧ N ≤ S.card := by
  obtain ⟨S,hs,he,hc⟩ := coarse_subset hx hg hB
  refine ⟨S,hs,he,?_⟩
  have hp : (0 : ℝ) < (B : ℝ)+g := by positivity
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_of_mul_le_mul_right _ hp
  apply le_trans _ hc
  have h₁ := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg g)
  have h₂ := mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ (X.card : ℝ)*g)
  have h₃ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N)]

theorem extra_size (hx : Separated X g) (hg : 0 < g) (hk : 1 ≤ κ*X.card)
    (hy : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ (M : ℤ)) (c : ℤ)
    (hw : ∀ x ∈ X, ∀ y ∈ Y, c+x+y ∈ W) (hl : (M : ℝ) ≤ κ*g*X.card) :
    (Y.card : ℝ) ≤ 2*κ*W.card := by
  have hp : 0 < X.card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero] at hk
    norm_num at hk
  have hi : 1 / (X.card : ℝ) ≤ κ := (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr hk
  apply (LevelProduct.spaced_estimate hx.spaced (Nat.cast_pos.mpr hg) hp hy c hw hl).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [hi]) (Nat.cast_nonneg W.card)

#print axioms coarse_subset
#print axioms separated_scale
#print axioms extra_size
end SumsetModerate
