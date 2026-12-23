import SumsetModerateResidues

/-!
# The central interval in a sum of two progressions

For coprime steps v,u, the interval [uv, (k-1)v+(l-1)u-uv]
is filled by iv+ju with i<k, j<l, provided u ≤ k, v ≤ l.
A congruence gives an initial j below v. Taking the greatest
admissible j forces the complementary index to be below k.
The resulting progression in the original integer coordinates
has a specified first generator and the exact length in Section 7.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
namespace SumsetModerate

variable {u v k l n d D g M : ℕ} {a b : ℤ} {T U : Finset ℤ}

private theorem first_residue (hco : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    ∃ j < v, j*u ≡ n [MOD v] := by
  let r := Nat.chineseRemainder hco 0 n
  have hlt : r.val < u*v := Nat.chineseRemainder_lt_mul hco 0 n hu.ne' hv.ne'
  obtain ⟨j, hj⟩ := Nat.modEq_zero_iff_dvd.mp r.property.1
  rw [hj] at hlt
  refine ⟨j, Nat.lt_of_mul_lt_mul_left hlt, ?_⟩
  rw [Nat.mul_comm, ← hj]
  exact r.property.2

/-- The coprime covering argument before restoring the common scale. -/
theorem central_interval (hco : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v)
    (hku : u ≤ k) (hlv : v ≤ l) (hn : u*v ≤ n)
    (hup : n + u*v ≤ (k-1)*v + (l-1)*u) :
    ∃ i < k, ∃ j < l, i*v + j*u = n := by
  let A := (range l).filter (fun j => j*u ≤ n ∧ j*u ≡ n [MOD v])
  obtain ⟨j₀, hj₀, hm⟩ := first_residue hco hu hv n
  have hj₀n : j₀*u ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hj₀.le).trans hn
  have hA : A.Nonempty :=
    ⟨j₀, mem_filter.mpr ⟨mem_range.mpr (hj₀.trans_le hlv), hj₀n, hm⟩⟩
  let j := A.max' hA
  have hj : j ∈ A := max'_mem _ hA
  obtain ⟨hjl, hjn, hjm⟩ := mem_filter.mp hj
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hjn).mp hjm
  have he : i*v + j*u = n := by rw [Nat.mul_comm, ← hi, Nat.sub_add_cancel hjn]
  refine ⟨i, ?_, j, mem_range.mp hjl, he⟩
  by_contra! hlarge
  have hku' := Nat.mul_le_mul_right v (hku.trans hlarge)
  have hkv := Nat.mul_le_mul_right v ((Nat.sub_le k 1).trans hlarge)
  have hnext : (j+v)*u ≤ n := by
    rw [Nat.add_mul, Nat.mul_comm v u]
    omega
  have hjv : j+v < l := by
    have h : (j+v)*u ≤ (l-1)*u := by
      rw [Nat.add_mul, Nat.mul_comm v u]
      omega
    have h' := Nat.le_of_mul_le_mul_right h hu
    omega
  have heq : (j+v)*u ≡ n [MOD v] := (Nat.add_modEq_right.mul_right u).trans hjm
  have hmem : j+v ∈ A := mem_filter.mpr ⟨mem_range.mpr hjv, hnext, heq⟩
  have : j+v ≤ j := le_max' A _ hmem
  omega

/-- Number of points from uv to the reflected endpoint, inclusive. -/
def middleLength (k l u v : ℕ) : ℕ := (k-1)*v + (l-1)*u + 1 - 2*(u*v)

namespace Reduced
variable (r : Reduced d D g u v)
include r

theorem middle_run (ht : Run T k a d) (hs : Run U l b D) (hku : u ≤ k) (hlv : v ≤ l) :
    Run (maskSum T U) (middleLength k l u v) (a + (u : ℤ)*d + b) g := by
  refine ⟨r.scale, ?_⟩
  intro n hn
  unfold middleLength at hn
  have hbound : (u*v+n) + u*v ≤ (k-1)*v + (l-1)*u := by omega
  obtain ⟨i, hi, j, hj, he⟩ :=
    central_interval r.coprime r.num r.den hku hlv (Nat.le_add_right _ _) hbound
  refine mem_maskSum.mpr ⟨_, ht.2 i hi, _, hs.2 j hj, ?_⟩
  have hz := congrArg (fun t : ℕ => (t : ℤ)*g) he
  rw [r.step, r.other]
  push_cast at hz ⊢
  linarith only [hz]

/-- Quantitative middle length with no clipped subtraction and
at most 1+2uv terms lost from k+l. -/
theorem middle_length (hM : u < M) (hv : v < 4*M) (hk : 10*M^2 + 10 ≤ k)
    (hl : 4*M ≤ l) :
    0 < middleLength k l u v ∧
    middleLength k l u v + 2*(u*v) = (k-1)*v + (l-1)*u + 1 ∧
    k+l ≤ middleLength k l u v + 1 + 2*(u*v) := by
  have ha := Nat.le_mul_of_pos_right (k-1) r.den
  have hb := Nat.le_mul_of_pos_right (l-1) r.num
  have hc : u*v ≤ 4*M^2 := by
    have := Nat.mul_le_mul hM.le hv.le
    simpa only [sq, ← Nat.mul_assoc, Nat.mul_comm M 4] using this
  unfold middleLength
  omega

/-- The first generator stays inside the original k-term progression. -/
theorem middle (ht : Run T k a d) (hs : Run U l b D)
    (hM : u < M) (hv : v < 4*M) (hk : 10*M^2 + 10 ≤ k) (hl : 4*M ≤ l) :
    ∃ m, Run (maskSum T U) m (a + (u : ℤ)*d + b) g ∧
      u < k ∧ 0 < m ∧ m + 2*(u*v) = (k-1)*v + (l-1)*u + 1 ∧
      k+l ≤ m + 1 + 2*(u*v) := by
  have hm : M ≤ M^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have huk : u < k := by omega
  exact ⟨_, r.middle_run ht hs huk.le (by omega), huk, r.middle_length hM hv hk hl⟩

end Reduced

#print axioms central_interval
#print axioms Reduced.middle
end SumsetModerate
