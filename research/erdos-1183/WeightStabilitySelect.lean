import WeightStabilityCore
import WeightedReservoirExtension

/-!
# Selection of an antichain with prescribed multiplicities

Within each antichain remove an element of maximum weight while there
are more than t weight values. Every removal costs at least t subset
sums. Partitioning the poset by principal-ideal size therefore reduces
the number of relevant weights to at most (c+1)t, at cost at most
(c+1)z/t elements when all comparability neighborhoods have size at
most c. Removing infrequent weights then permits a simultaneous choice
of R pairwise incomparable representatives of each surviving weight.
The explicit error terms below are uniform in the sizes of the weights.
-/

set_option autoImplicit false
namespace WeightStability
open Finset WeightedPoset WeightEqual
variable {P : Type} {a : P → ℕ} {U : Finset P} {x : P}

section Pruning
variable [DecidableEq P]

/-- Subtract each distinct smaller weight from the full weight. The
resulting sums are all above the maximum after deleting x. -/
theorem new_sums (hx : x ∈ U) (hmax : ∀ y ∈ U, a y ≤ a x) :
    (sums a (U.erase x)).card + ((U.image a).erase (a x)).card ≤ (sums a U).card := by
  let B := (U.image a).erase (a x)
  let f := fun v => mass a U - v
  have hm : mass a (U.erase x) + a x = mass a U := sum_erase_add U a hx
  have hB (v : ℕ) (hv : v ∈ B) :
      v ≤ mass a U ∧ f v ∈ sums a U ∧ mass a (U.erase x) < f v := by
    obtain ⟨hn, hv⟩ := mem_erase.mp hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have he : mass a (U.erase y) + a y = mass a U := sum_erase_add U a hy
    have hyx := hmax y hy
    have hf : f (a y) = mass a (U.erase y) := by unfold f; omega
    rw [hf]
    exact ⟨by omega, mem_sums.mpr ⟨_, erase_subset _ _, rfl⟩, by omega⟩
  have hi : Set.InjOn f (B : Set ℕ) := by
    intro u hu v hv he
    have hu' := (hB u hu).1
    have hv' := (hB v hv).1
    unfold f at he
    omega
  have hd : Disjoint (sums a (U.erase x)) (B.image f) := by
    apply disjoint_left.mpr
    intro v hv hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    exact (hB u hu).2.2.not_ge (sums_le hv)
  have hh : sums a (U.erase x) ∪ B.image f ⊆ sums a U :=
    union_subset (sums_mono _ (erase_subset _ _))
      (image_subset_iff.mpr (fun v hv => (hB v hv).2.1))
  have hc := card_le_card hh
  rwa [card_union_of_disjoint hd, card_image_of_injOn hi] at hc

/-- The surviving values cover all but at most the number of sums
divided by t elements. The inequality also holds for t = 0. -/
theorem prune (a : P → ℕ) (U : Finset P) (t : ℕ) :
    ∃ W : Finset ℕ, W.card ≤ t ∧
      t * (U.filter (fun y => a y ∉ W)).card ≤ (sums a U).card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hc : (U.image a).card ≤ t
    · refine ⟨U.image a, hc, ?_⟩
      have hz : U.filter (fun y => a y ∉ U.image a) = ∅ := by
        ext y
        simp only [mem_filter, notMem_empty, iff_false]
        exact fun h => h.2 (mem_image_of_mem _ h.1)
      rw [hz, card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    have hne : U.Nonempty := card_pos.mp (lt_of_lt_of_le
      ((Nat.zero_le t).trans_lt (lt_of_not_ge hc)) card_image_le)
    obtain ⟨x, hx, hmax⟩ := U.exists_max_image a hne
    obtain ⟨W, hw, hm⟩ := ih _ (erase_ssubset hx)
    have hq := new_sums hx hmax
    rw [card_erase_of_mem (mem_image_of_mem a hx)] at hq
    let B := (U.erase x).filter (fun y => a y ∉ W)
    have hsub : U.filter (fun y => a y ∉ W) ⊆ insert x B := by
      intro y hy
      obtain ⟨hy, hn⟩ := mem_filter.mp hy
      by_cases he : y = x
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨he, hy⟩, hn⟩))
    refine ⟨W, hw, ?_⟩
    have hle := Nat.mul_le_mul_left t ((card_le_card hsub).trans (card_insert_le x B))
    rw [Nat.mul_add, Nat.mul_one] at hle
    change t * B.card ≤ _ at hm
    omega

end Pruning

variable [PartialOrder P] [Fintype P] {c : ℕ}

noncomputable def past (x : P) : Finset P := by
  classical
  exact univ.filter (fun y => y ≤ x)

theorem mem_past {y : P} : y ∈ past x ↔ y ≤ x := by
  classical
  simp [past]

noncomputable def layer (P : Type) [PartialOrder P] [Fintype P] (i : ℕ) : Finset P :=
  univ.filter (fun x : P => (past x).card = i)

theorem layer_ac (P : Type) [PartialOrder P] [Fintype P] (i : ℕ) : AC (layer P i) := by
  intro x hx y hy hn hle
  have hsub : past x ⊂ past y := by
    refine ⟨fun _ h => mem_past.mpr ((mem_past.mp h).trans hle), ?_⟩
    exact fun h => hn (le_antisymm hle (mem_past.mp (h (mem_past.mpr le_rfl))))
  have ht := card_lt_card hsub
  rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2] at ht
  exact lt_irrefl _ ht

omit [PartialOrder P] in
/-- Elements whose weights are outside W. -/
noncomputable def missed (a : P → ℕ) (W : Finset ℕ) : Finset P :=
  univ.filter (fun x => a x ∉ W)

omit [PartialOrder P] in
theorem mem_missed {W : Finset ℕ} : x ∈ missed a W ↔ a x ∉ W := by simp [missed]

/-- Pool the selected values from at most c+1 antichains. -/
theorem few_weights (hc : Bounded P c) (a : P → ℕ) (t : ℕ) :
    ∃ W : Finset ℕ, W.card ≤ (c+1)*t ∧
      t * (missed a W).card ≤ (c+1) * (support a).card := by
  classical
  choose F hF hmass using (fun i : ℕ => prune a (layer P i) t)
  let B := fun i => (layer P i).filter (fun x => a x ∉ F i)
  let W := (range (c+1)).biUnion F
  have hw : W.card ≤ (c+1)*t := by
    simpa only [card_range] using card_biUnion_le_card_mul (range (c+1)) F t (fun i _ => hF i)
  have hsub : missed a W ⊆ (range (c+1)).biUnion B := by
    intro x hx
    have hpc : (past x).card ≤ c :=
      (card_le_card (show past x ⊆ linked x from fun _ hy =>
        mem_linked.mpr (.inr (mem_past.mp hy)))).trans (hc x)
    have hi := mem_range.mpr (Nat.lt_succ_of_le hpc)
    refine mem_biUnion.mpr ⟨(past x).card, hi, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ x, rfl⟩, ?_⟩⟩
    exact fun h => mem_missed.mp hx (mem_biUnion.mpr ⟨_, hi, h⟩)
  refine ⟨W, hw, ?_⟩
  calc
    _ ≤ t * ∑ i ∈ range (c+1), (B i).card :=
      Nat.mul_le_mul_left t ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i ∈ range (c+1), t * (B i).card := mul_sum _ _ _
    _ ≤ ∑ _i ∈ range (c+1), (support a).card :=
      sum_le_sum (fun i _ => (hmass i).trans (sums_card_le a (layer_ac P i)))
    _ = _ := by simp

omit [PartialOrder P] in
/-- All occurrences of a specified weight. -/
noncomputable def copies (a : P → ℕ) (w : ℕ) : Finset P :=
  univ.filter (fun y => a y = w)

/-- Retain values with enough occurrences to avoid all conflicts
from the eventual reserve. -/
theorem frequent_weights (hc : Bounded P c) (a : P → ℕ) (t R : ℕ) :
    let L := (c+1)*t
    ∃ W : Finset ℕ, W.card ≤ L ∧
      (∀ w ∈ W, L*R*c < (copies a w).card) ∧
      t * (missed a W).card ≤ (c+1)*(support a).card + t*(L*(L*R*c)) := by
  classical
  intro L
  obtain ⟨F, hf, hm⟩ := few_weights hc a t
  let W := F.filter (fun w => L*R*c < (copies a w).card)
  have hs : W ⊆ F := filter_subset _ _
  have hsub : missed a W ⊆ missed a F ∪ (F \ W).biUnion (copies a) := by
    intro y hy
    by_cases h : a y ∈ F
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨a y,
        mem_sdiff.mpr ⟨h, mem_missed.mp hy⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩))
    · exact mem_union.mpr (.inl (mem_missed.mpr h))
  have hn (w : ℕ) (hw : w ∈ F \ W) : (copies a w).card ≤ L*R*c :=
    le_of_not_gt (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, h⟩))
  have hd : ((F \ W).biUnion (copies a)).card ≤ L*(L*R*c) :=
    (card_biUnion_le_card_mul _ _ _ hn).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hf))
  have h := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
  refine ⟨W, (card_le_card hs).trans hf, fun _ h => (mem_filter.mp h).2, ?_⟩
  have he := Nat.mul_le_mul_left t h
  rw [Nat.mul_add] at he
  exact he.trans (Nat.add_le_add_right hm _)

/-- Greedy choice of pairwise incomparable representatives for arbitrary
large lists of candidates. The function is required only on the index set. -/
theorem representatives [Nonempty P] [DecidableEq P] {ι : Type}
    (hc : Bounded P c) (F : ι → Finset P) (S : Finset ι)
    (hlarge : ∀ i ∈ S, S.card*c < (F i).card) :
    ∃ e : ι → P, Set.InjOn e (S : Set ι) ∧ AC (S.image e) ∧ (∀ i ∈ S, e i ∈ F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    exact ⟨fun _ => p, by simp, by simp [AC], by simp⟩
  | @insert i S hi ih =>
    have hss := Nat.mul_le_mul_right c (card_le_card (subset_insert i S))
    obtain ⟨e, hin, hac, hmem⟩ := ih (fun j hj =>
      hss.trans_lt (hlarge j (mem_insert_of_mem hj)))
    have hbound : (neighbors (S.image e)).card < (F i).card :=
      (neighbors_card hc _).trans_lt ((Nat.mul_le_mul_right _ card_image_le).trans_lt
        (hss.trans_lt (hlarge i (mem_insert_self _ _))))
    obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card hbound
    have hnew : x ∉ S.image e := fun h => hn (subset_neighbors _ h)
    let g := Function.update e i x
    have hg : g i = x := by simp [g]
    have he (j : ι) (hj : j ∈ S) : g j = e j := by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [g, hji]
    have him : (insert i S).image g = insert x (S.image e) := by
      rw [image_insert, hg, image_congr he]
    refine ⟨g, ?_, ?_, ?_⟩
    · apply injOn_of_card_image_eq
      rw [him, card_insert_of_notMem hnew, card_insert_of_notMem hi, card_image_of_injOn hin]
    · rw [him]
      unfold AC
      rw [coe_insert]
      exact hac.insert (fun y hy _ h => hn (mem_neighbors.mpr
        ⟨y, hy, mem_linked.mpr (.inl h)⟩)) (fun y hy _ h => hn (mem_neighbors.mpr
        ⟨y, hy, mem_linked.mpr (.inr h)⟩))
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rwa [hg]
      · rw [he j hj]
        exact hmem _ hj

/-- Select an antichain whose subset sums realize the entire prescribed
family of bounded sums of W. -/
theorem reserve (hc : Bounded P c) (a : P → ℕ) (R L : ℕ) {W : Finset ℕ}
    (hne : W.Nonempty) (hw : W.card ≤ L)
    (hfreq : ∀ w ∈ W, L*R*c < (copies a w).card) :
    ∃ V : Finset P, AC V ∧ V.card ≤ L*R ∧ (∀ v ∈ V, a v ∈ W) ∧
      WeightedReservoir.sums W R ⊆ sums a V := by
  classical
  obtain ⟨w, hw'⟩ := hne
  obtain ⟨x, _⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (hfreq w hw'))
  letI : Nonempty P := ⟨x⟩
  let S := W ×ˢ range R
  have hs : S.card ≤ L*R := by
    unfold S
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ hw
  obtain ⟨e, hi, hac, hmem⟩ := representatives hc (fun p : ℕ × ℕ => copies a p.1) S
    (fun p hp => (Nat.mul_le_mul_right c hs).trans_lt (hfreq _ (mem_product.mp hp).1))
  have he (p : ℕ × ℕ) (hp : p ∈ S) : a (e p) = p.1 := (mem_filter.mp (hmem p hp)).2
  refine ⟨S.image e, hac, card_image_le.trans hs, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    rw [he p hp]
    exact (mem_product.mp hp).1
  · exact WeightedReservoir.realize_copies e a (S.image e) hi
      (fun _ hp => mem_image_of_mem _ hp) he

#print axioms new_sums
#print axioms prune
#print axioms few_weights
#print axioms frequent_weights
#print axioms representatives
#print axioms reserve
end WeightStability
