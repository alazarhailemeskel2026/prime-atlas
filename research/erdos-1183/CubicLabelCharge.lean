import CubicLabelAnchor
import CubicLabelGap

/-!
# Charging extensions by the normalized weight

For a prescribed anchor, sum the reciprocal normalized weights of the
distinct extensions. Partitioning by the complementary divisor removes
the loss of summing over different possible divisors. The estimate is
also proved for a projection of an arbitrary finite family of starts
and steps, retaining only one representative of each distinct record.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

open Finset
noncomputable section

variable {α : Type*} {Q P a i L : ℕ}

lemma normalized_pos (hp : 0 < P) (ha : a ∈ Q.divisors) : 0 < normalized Q P a :=
  (extension_pos hp ha).trans_le (normalized_ge hp ha)

/-- The step can vary, so the weight is evaluated at the divisor of
the individual extension. -/
theorem anchor_charge (hq : Valid Q) (hp : 0 < P) (hi : i < L)
    (S : Finset α) (start step : α → ℕ)
    (hs : ∀ u ∈ S, ∀ v ∈ S,
      pair Q P (start u + i * step u) = pair Q P (start v + i * step v))
    (hinj : ∀ u ∈ S, ∀ v ∈ S, level Q (step u) = level Q (step v) →
      (∀ z < L, pair Q P (start u + z * step u) = pair Q P (start v + z * step v)) → u = v) :
    (∑ u ∈ S, (normalized Q P (level Q (step u)))⁻¹) ≤ anchorLoss L := by
  let f := fun u => level Q (step u)
  have hm : ∀ u ∈ S, f u ∈ Q.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨level_dvd _ _, hq.sq.ne_zero⟩
  calc
    _ = ∑ a ∈ Q.divisors, ∑ _u ∈ S with f _u = a, (normalized Q P a)⁻¹ :=
      (sum_fiberwise_of_maps_to' hm (fun a => (normalized Q P a)⁻¹)).symm
    _ ≤ ∑ a ∈ Q.divisors, anchorLoss L * (extensionCost Q P a / normalized Q P a) := by
      apply sum_le_sum
      intro a ha
      let T := S.filter (fun u => f u = a)
      have sub : T ⊆ S := filter_subset _ _
      have he (u) (hu : u ∈ T) : level Q (step u) = a := (mem_filter.mp hu).2
      have hbound := anchor_sites hq.sq hq.prime hp ha hi T start step he
        (fun u hu v hv => hs u (sub hu) v (sub hv))
        (fun u hu v hv => hinj u (sub hu) v (sub hv) ((he u hu).trans (he v hv).symm))
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr (normalized_pos hp ha).le)
    _ = _ := by rw [← mul_sum, normalization hq.pos hp, mul_one]

/-- The divisor and the full pair of words are the observed record. -/
def record (Q P L n d : ℕ) : ℕ × (Fin L → ℕ × ℕ) :=
  (level Q d, fun z => pair Q P (n + z.val * d))

theorem projected_charge (hq : Valid Q) (hp : 0 < P) (hi : i < L)
    (S : Finset α) (start step : α → ℕ)
    (hs : ∀ u ∈ S, ∀ v ∈ S,
      pair Q P (start u + i * step u) = pair Q P (start v + i * step v)) :
    (∑ b ∈ S.image (fun u => record Q P L (start u) (step u)), (normalized Q P b.1)⁻¹) ≤
      anchorLoss L := by
  classical
  let T := S.image fun u => record Q P L (start u) (step u)
  have rep (b : ↥T) : ∃ u ∈ S, record Q P L (start u) (step u) = b.val :=
    mem_image.mp b.property
  choose u hu eu using rep
  let n := fun b => start (u b)
  let d := fun b => step (u b)
  have he (b : ↥T) : record Q P L (n b) (d b) = b.val := eu b
  calc
    _ = ∑ b ∈ T.attach, (normalized Q P b.val.1)⁻¹ :=
      (sum_attach T (fun b => (normalized Q P b.1)⁻¹)).symm
    _ = ∑ b ∈ T.attach, (normalized Q P (level Q (d b)))⁻¹ := by
      apply sum_congr rfl
      intro b _
      rw [← he b]
      rfl
    _ ≤ _ := by
      apply anchor_charge hq hp hi T.attach n d
      · exact fun b _ c _ => hs _ (hu b) _ (hu c)
      · intro b _ c _ hlev hw
        apply Subtype.ext
        rw [← he b, ← he c]
        exact Prod.ext hlev (funext fun z => hw z.val z.isLt)

#print axioms anchor_charge
#print axioms projected_charge

end
end Erdos1183.CubicLabel
