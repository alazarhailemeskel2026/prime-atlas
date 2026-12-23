import WeightStabilitySelect
import WeightStabilityExtend
import Mathlib.Data.Nat.Find

/-!
# An explicit progression bound for bounded comparability

Let c bound the number of elements comparable with each point, counting
the point itself. Put A = c(c+1). For every positive integer t with
z ≤ t^6, the longest progression in the support has length at least
n - (2A+A²)t^5. The choice of t can also satisfy t^6 ≤ 64z.

The proof uses R = t^3 representatives of each retained weight. The
selection estimate and the extension through the remaining order are
combined before choosing the parameters.
-/

set_option autoImplicit false
namespace WeightStability
open Finset WeightedPoset WeightEqual
variable {P : Type} [PartialOrder P] [Fintype P] {a : P → ℕ}
variable {c b d l : ℕ}

/-- Charge the neighbors of the reserve and all missed elements. -/
theorem charge_neighbors (hc : Bounded P c) (hc' : 0 < c)
    (ha : ∀ x, 0 < a x) (hp : Longest (support a) b d l)
    (R L : ℕ) (hz : (support a).card < (R+1)^2)
    {W : Finset ℕ} (hw : W.card ≤ L)
    (hf : ∀ w ∈ W, L*R*c < (copies a w).card) :
    Fintype.card P ≤ l + L*R*c + (missed a W).card*c := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hne
  · have he : missed a ∅ = univ := by ext x; simp [mem_missed]
    rw [he, card_univ]
    have h := Nat.mul_le_mul_left (Fintype.card P) hc'
    rw [Nat.mul_one] at h
    omega
  obtain ⟨V, hv, hsize, _, hres⟩ := reserve hc a R L hne hw hf
  obtain ⟨T, ht, he, hdown, hn⟩ := remaining hc V (missed a W)
  have hwt (x : P) (hx : x ∈ T) : a x ∈ W := by
    by_contra h
    exact disjoint_left.mp he hx (mem_missed.mpr h)
  have hpos (w : ℕ) (h : w ∈ W) : 0 < w := by
    obtain ⟨x, hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (hf w h))
    rw [← (mem_filter.mp hx).2]
    exact ha x
  obtain ⟨s, g, hg, hs⟩ := reserve_progression ha hv ht hdown hwt hne hpos hres hz
  have hl := hp.2.2 s g _ hg hs
  have hq := Nat.mul_le_mul_right c hsize
  omega

/-- Cost with the weight threshold t and the number R of copies still
independent. No restriction on z in terms of the number of elements. -/
theorem bounded_finite (hc : Bounded P c) (hc' : 0 < c)
    (ha : ∀ x, 0 < a x) (hp : Longest (support a) b d l)
    (t R : ℕ) (hz : (support a).card < (R+1)^2) :
    let A := c*(c+1)
    t * Fintype.card P ≤ t*l + A*(support a).card + t*(A*t + (A*t)^2)*R := by
  intro A
  let L := (c+1)*t
  obtain ⟨W, hw, hf, hmiss⟩ := frequent_weights hc a t R
  have h := charge_neighbors hc hc' ha hp R L hz hw hf
  calc
    _ ≤ t * (l + L*R*c + (missed a W).card*c) := Nat.mul_le_mul_left _ h
    _ = t*(l + L*R*c) + c*(t*(missed a W).card) := by ring
    _ ≤ t*(l + L*R*c) + c*((c+1)*(support a).card + t*(L*(L*R*c))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hmiss) _
    _ = _ := by unfold A L; ring

/-- Balance the two errors at the sixth root of the support size. -/
theorem bounded_sixth (hc : Bounded P c) (hc' : 0 < c)
    (ha : ∀ x, 0 < a x) (hp : Longest (support a) b d l)
    {t : ℕ} (ht : 0 < t) (hz : (support a).card ≤ t^6) :
    let A := c*(c+1)
    Fintype.card P ≤ l + (2*A + A^2)*t^5 := by
  intro A
  have hR : (support a).card < (t^3 + 1)^2 := by
    calc
      _ ≤ t^6 := hz
      _ = (t^3)^2 := by ring
      _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  have h := bounded_finite hc hc' ha hp t (t^3) hR
  have h56 := Nat.pow_le_pow_right ht (show 5 ≤ 6 by decide)
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    _ ≤ t*l + A*(support a).card + t*(A*t + (A*t)^2)*t^3 := h
    _ ≤ t*l + A*t^6 + t*(A*t + (A*t)^2)*t^3 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _) _
    _ = t*l + A*t^6 + A*t^5 + A^2*t^6 := by ring
    _ ≤ t*l + A*t^6 + A*t^6 + A^2*t^6 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h56) _) _
    _ = _ := by ring

theorem sixth_root {z : ℕ} (hz : 0 < z) : ∃ t : ℕ, 0 < t ∧ z ≤ t^6 ∧ t^6 ≤ 64*z := by
  have ex : ∃ t : ℕ, z ≤ t^6 := by
    refine ⟨z, ?_⟩
    simpa only [pow_one] using Nat.pow_le_pow_right hz (show 1 ≤ 6 by decide)
  let t := Nat.find ex
  have h := Nat.find_spec ex
  change z ≤ t^6 at h
  have ht : 0 < t := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, zero_pow (by decide)] at h
    omega
  refine ⟨t, ht, h, ?_⟩
  by_cases he : t = 1
  · rw [he, one_pow]
    omega
  have hprev : (t-1)^6 < z := lt_of_not_ge (Nat.find_min ex (show t-1 < t by omega))
  calc
    t^6 ≤ (2*(t-1))^6 := Nat.pow_le_pow_left (by omega) _
    _ = 64*(t-1)^6 := by ring
    _ ≤ 64*z := Nat.mul_le_mul_left _ hprev.le

/-- The finite form of an error of order z^(5/6), with a witness for
the only rounding operation. -/
theorem bounded_progression (hc : Bounded P c) (hc' : 0 < c)
    (ha : ∀ x, 0 < a x) (hp : Longest (support a) b d l) :
    let A := c*(c+1)
    ∃ t : ℕ, 0 < t ∧ (support a).card ≤ t^6 ∧ t^6 ≤ 64*(support a).card ∧
      Fintype.card P ≤ l + (2*A + A^2)*t^5 := by
  intro A
  have hh := (support_bounds a ha).1
  obtain ⟨t, ht, hz, hz'⟩ := sixth_root (show 0 < (support a).card by omega)
  exact ⟨t, ht, hz, hz', bounded_sixth hc hc' ha hp ht hz⟩

#print axioms bounded_finite
#print axioms bounded_sixth
#print axioms bounded_progression
end WeightStability
