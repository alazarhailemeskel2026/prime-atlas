import LabelPrefixGroup

/-!
# Weighted predecessor sums through every allowed anchor

Each fiber fixes the entire predecessor observation including the
earlier divisors. The slow letters identify the prescribed anchor
position uniquely in this fiber. Applying the normalized cubic
extension bound to that single position leaves the polynomial cost
2^20 (m+1)^26, independent of the modulus and of the number of
available progressions. The result concerns distinct observations.
-/

set_option autoImplicit false
open Finset Erdos1183.CubicLabel
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V W X : Type} {N : ℕ} {K : Keys L V N} {F : Family K W X}
  [Fintype X] {i m : ℕ}

def poly (m : ℕ) : ℕ := 2^20 * (m + 1)^26

theorem anchor_price {k : ℕ} (hk : k ≤ m) : anchorLoss k ≤ poly m :=
  (anchorLoss_le k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ hk) _))

namespace Family
variable (F)

def cost (w : F.Record i) := normalized (K.Q i) (mesh (K.Q i)) (F.divisor w i)

theorem cost_pos (w : F.Record i) : 0 < F.cost w :=
  normalized_pos (mesh_pos _) (Nat.mem_divisors.mpr
    ⟨level_dvd _ _, (K.valid _).sq.ne_zero⟩)

theorem root_of_cut {j : ℕ} {w : F.Record i} {t : F.Record j} (h : F.cut j w = t) :
    F.root w = F.root t := (F.root_cut _ _).symm.trans (congrArg _ h)

/-- Full reconstruction inside a predecessor fiber. -/
theorem successor_eq {w w' : F.Record (i+1)} {t : F.Record i}
    (hw : F.cut i w = t) (hw' : F.cut i w' = t)
    (hd : F.divisor w (i+1) = F.divisor w' (i+1))
    (hp : ∀ z < F.len (F.root t), pair (K.Q (i+1)) (mesh (K.Q (i+1))) (F.coordinate w z) =
        pair (K.Q (i+1)) (mesh (K.Q (i+1))) (F.coordinate w' z)) : w = w' := by
  have h₁ := F.root_of_cut hw
  have h₂ := F.root_of_cut hw'
  apply F.ext (h₁.trans h₂.symm)
  · intro z hz
    have ht : z < F.len (F.root t) := by rwa [← h₁]
    have hz' : z < F.len (F.root w') := by rwa [h₂]
    apply (K.next_eq (i := i) (F.inside w hz) (F.inside w' hz')).mpr
    exact ⟨by rw [← F.value_cut i w hz,← F.value_cut i w' hz',hw,hw'],hp z ht⟩
  · intro j hj
    rcases eq_or_ne j (i+1) with rfl|hne
    · exact hd
    · have hj' : j ∈ Icc 1 i := by
        obtain ⟨h₁',h₂'⟩ := mem_Icc.mp hj
        exact mem_Icc.mpr ⟨h₁',by omega⟩
      rw [← F.divisor_cut w hj',← F.divisor_cut w' hj',hw,hw']

#print axioms successor_eq
end Family

namespace Group
variable (G : Group F)

/-- The coefficient carried into the new stage. -/
def before (Y : F.Record i → ℝ) (w : F.Record (i+1)) :=
  Y (F.cut i w) * (F.cost w)⁻¹

theorem before_pos {Y : F.Record i → ℝ} (hY : ∀ w ∈ G.R i, 0 < Y w)
    {w : F.Record (i+1)} (hw : w ∈ G.R (i+1)) : 0 < before Y w :=
  mul_pos (hY _ (G.cut_mem i hw)) (inv_pos.mpr (F.cost_pos w))

theorem fiber (hd : F.Distinct) (v : V) (t : F.Record i)
    (S : Finset (F.Record (i+1)))
    (hv : ∀ w ∈ S, v ∈ G.anchor w)
    (hc : ∀ w ∈ S, F.cut i w = t) :
    (∑ w ∈ S, (F.cost w)⁻¹) ≤ anchorLoss (F.len (F.root t)) := by
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,sum_empty]
    exact Nat.cast_nonneg _
  obtain ⟨z,hz,he⟩ := G.mem_anchor.mp (hv a ha)
  have hza := (G.mem_placed.mp hz).1
  have ha₁ := F.root_of_cut (hc a ha)
  have ht : z < F.len (F.root t) := by rwa [← ha₁]
  have hw (w) (h : w ∈ S) := F.root_of_cut (hc w h)
  have hp (w) (h : w ∈ S) : z < F.len (F.root w) := by rwa [hw w h]
  have heq (w) (h : w ∈ S) : F.value w z = v :=
    G.same_anchor hd (ha₁.trans (hw w h).symm) (hv w h) hza he
  apply anchor_charge (K.valid (i+1)) (mesh_pos _) ht S
    (fun w => F.origin w) (fun w => F.stride w)
  · intro w h w' h'
    exact ((K.next_eq (i := i) (F.inside w (hp w h)) (F.inside w' (hp w' h'))).mp
      ((heq w h).trans (heq w' h').symm)).2
  · intro w h w' h' heq' hp'
    exact F.successor_eq (hc w h) (hc w' h') heq' hp'

/-- The projected anchor sum costs only one polynomial factor. -/
theorem precursor (hd : F.Distinct) (hs : G.Short m)
    {Y : F.Record i → ℝ} (hY : ∀ w ∈ G.R i, 0 ≤ Y w) (v : V) :
    (∑ w ∈ G.through (i+1) v, before Y w) ≤
      poly m * ∑ t ∈ G.through i (K.lower i (i+1) v), Y t := by
  have hm : ∀ w ∈ G.through (i+1) v, F.cut i w ∈ G.through i (K.lower i (i+1) v) :=
    fun _ hw => G.cut_through (Nat.le_succ _) hw
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro t ht
  let S := (G.through (i+1) v).filter fun w => F.cut i w = t
  have hc : ∀ w ∈ S, F.cut i w = t := fun _ hw => (mem_filter.mp hw).2
  have hv : ∀ w ∈ S, v ∈ G.anchor w :=
    fun _ hw => (G.mem_through.mp (mem_filter.mp hw).1).2
  have ht' := (G.mem_through.mp ht).1
  have hf := (G.fiber hd v t S hv hc).trans (Nat.cast_le.mpr
    (anchor_price (hs _ (G.mem_R.mp ht'))))
  calc
    _ = ∑ w ∈ S, Y t * (F.cost w)⁻¹ := by
      apply sum_congr rfl
      intro w hw
      rw [before,hc w hw]
    _ = (∑ w ∈ S, (F.cost w)⁻¹) * Y t := by rw [← mul_sum,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (hY _ ht')

#print axioms fiber
#print axioms precursor
end Group
end LabelPrefix
