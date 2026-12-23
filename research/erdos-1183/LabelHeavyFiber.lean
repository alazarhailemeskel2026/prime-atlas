import LabelHeavyGap
import GeoLabelHeavyData

/-!
# Combining heavy-site costs

A primary record is the entire ordered slow word. On each such fiber
the norm and auxiliary estimate supplies the enlarged letters just at
heavy positions. The result retains both the primary record and the
actual positions and labels used by a middle test. Counting the test
alone is a projection of this stronger bound.
-/

set_option autoImplicit false
open Finset Real ForcedWord GeoLabel
open scoped Classical
noncomputable section

namespace LabelHeavy

variable {β : Type} {m k J N x d : ℕ} {c : Config}
  {slow : ℕ → β} {F : Aux β} {ε : ℝ}

/-- A high norm coordinate is fixed by its own rounding. A high
auxiliary label is fixed by equality of all later roundings. -/
theorem tail (hgeo : ∀ j ≥ J, c.retained (GeoLabel.index j))
    (haux : ∀ j ≥ F.first, ∀ a < N, ∀ b < N,
      (∀ l, c.retained (l+1) → 2^j ≤ l+1 → cell l a = cell l b) →
      F.label slow j a = F.label slow j b)
    (hf : Inside N x d k)
    (ho : c.ordinary m x d k) : TailFixed slow J F m k x d := by
  have hc (j : ℕ) (hj : j < k) (l : ℕ) (hl : c.retained (l+1))
      (ht : (m:ℝ)^(1.001:ℝ) < ((l+1:ℕ):ℝ)) :
      cell l (x + j*d) = cell l x := by
    apply ho j hj l hl
    rw [show (1001/1000:ℝ) = 1.001 by norm_num]
    simpa only [Nat.cast_add, Nat.cast_one] using ht
  constructor
  · intro j hj ht i hi
    have hp : 1 ≤ GeoLabel.index j :=
      Nat.cast_pos.mp ((by positivity : (0:ℝ) ≤ (m:ℝ)^(1.001:ℝ)).trans_lt ht)
    have he := Nat.sub_add_cancel hp
    have hh := sphere_cell (hc i hi (GeoLabel.index j-1)
      (by rw [he]; exact hgeo j hj) (by rw [he]; exact ht))
    rwa [he] at hh
  · intro j hj ht i hi
    have hx : x < N := by simpa using hf 0 (Nat.zero_le i |>.trans_lt hi)
    exact haux j hj _ (hf i hi) x hx (fun l hl hu =>
      hc i hi l hl (ht.trans_le (Nat.cast_le.mpr hu)))

variable {P : ℕ × ℕ → Prop}

/-- Both layers use the same prescribed letter. No factor for the
support of the heavy positions is charged. -/
theorem joint_bits (hm : 0 < m) (hk : (k:ℝ) ≤ m)
    (hg : HeavyEstimate 1 2 ε m)
    (hJ : ∀ j ≥ J, Large (GeoLabel.index j))
    (hr : Refines slow J) (ht : ∀ a, P a → TailFixed slow J F m k a.1 a.2)
    (v : Enlarged β J)
    (hv : ∀ a, P a → ∃ i ∈ heavy slow m a.1 a.2 k,
      extend slow J F (a.1 + i*a.2) = v)
    (hs : Bits P (fun a (i : Fin k) => slow (a.1 + i.val*a.2)) (ε * m)) :
    Bits P (fun a => ((fun i : Fin k => slow (a.1 + i.val*a.2)), selected slow J F m k a))
      (2 * ε * m) := by
  rw [two_mul, add_mul]
  apply hs.branch
  intro w
  let Q := fun a : ℕ × ℕ => P a ∧ (fun i : Fin k => slow (a.1 + i.val*a.2)) = w
  have hl : (k:ℝ) ≤ 1 * (m:ℝ) := by simpa using hk

  have hrep (a : ℕ × ℕ) (ha : Q a) : Gap slow 2 m k a.1 a.2 := by
    obtain ⟨u,hu,_⟩ := hv a ha.1
    obtain ⟨i,j,hij,hj,he,hgap⟩ := near_pair hm zero_lt_one hl hu
    exact ⟨i,j,hij,hj,by simpa using hgap,he⟩
  have hpoint (a : ℕ × ℕ) (ha : Q a) :
      ∃ i < k, extend slow J F (a.1 + i*a.2) = v := by
    obtain ⟨i,hi,he⟩ := hv a ha.1
    exact ⟨i,mem_range.mp (mem_filter.mp hi).1,he⟩
  have h := hg slow J F k Q hJ hr hl
    (fun _ ha _ hb i hi => congrFun (ha.2.trans hb.2.symm) ⟨i,hi⟩)
    (fun a ha => ht a ha.1) hrep
    (fun _ _ => heavy_card hm hl) v hpoint
  exact h.determines (fun _ ha _ hb he => Prod.ext (ha.2.trans hb.2.symm) he)

#print axioms tail
#print axioms joint_bits

end LabelHeavy
