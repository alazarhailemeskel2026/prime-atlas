import GJModel
import SupportBound

/-! Partition the Boolean inputs according to a chosen set of coordinates.
A fixed assignment to those coordinates changes only the constant terms
on the remaining Boolean cube. -/

namespace GJ
noncomputable section
open Finset
open scoped Classical
variable {α ι : Type*} [Fintype α]

/-- Coefficients left after all variables outside S are fixed. -/
def restrict (S : α → Prop) (a : ι → α → ℝ) : ι → {j // S j} → ℝ :=
  fun i j => a i j

/-- New constants after fixing the coordinates in S. -/
def moved (S : α → Prop) [DecidablePred S] (a : ι → α → ℝ) (b : ι → ℝ)
    (u : {j // S j} → Bool) : ι → ℝ :=
  fun i => b i + value (restrict S a i) u

private theorem valid_split (S : α → Prop) [DecidablePred S]
    (a : ι → α → ℝ) (b : ι → ℝ)
    (u : {j // S j} → Bool) (v : {j // ¬ S j} → Bool) :
    Valid a b ((Equiv.piEquivPiSubtypeProd S (fun _ => Bool)).symm (u,v)) ↔
    Valid (restrict (fun j => ¬ S j) a) (moved S a b u) v := by
  let w := (Equiv.piEquivPiSubtypeProd S (fun _ => Bool)).symm (u,v)
  have h (i : ι) : b i + value (a i) w =
      moved S a b u i + value (restrict (fun j => ¬ S j) a i) v := by
    unfold moved restrict value
    rw [← Fintype.sum_subtype_add_sum_subtype S, add_assoc]
    have hu (j : {j // S j}) : w j = u j := by
      simp [w, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]
    have hv (j : {j // ¬ S j}) : w j = v j := by
      simp [w, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]
    simp only [hu, hv]
  unfold Valid
  apply forall_congr'
  intro i
  rw [h i]

/-- The number of valid points is the sum of the numbers on the slices.
All slices have identical coefficients on the unexposed variables. -/
theorem card_split (S : α → Prop) [DecidablePred S]
    (a : ι → α → ℝ) (b : ι → ℝ) :
    (hits a b).card =
      ∑ u : {j // S j} → Bool, (hits (restrict (fun j => ¬ S j) a) (moved S a b u)).card := by
  classical
  unfold hits
  simp_rw [Finset.card_filter]
  rw [← (Equiv.piEquivPiSubtypeProd S (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  apply sum_congr (by ext; simp)
  intro v _
  simp only [valid_split]

/-- Square the density and combine the bounds for the newly exposed
coordinates and the strongest surviving slice. -/
private theorem combine {s r d f g h : ℕ}
    (hs : (s+4) * f^2 ≤ 4 * (2^s)^2)
    (hd : (d+4) * g^2 ≤ 4 * (2^r)^2)
    (hh : h ≤ f * g) :
    (s+d+4) * h^2 ≤ 4 * (2^(s+r))^2 := by
  have hcoeff : 4 * (s+d+4) ≤ (s+4) * (d+4) := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  calc
    4 * ((s+d+4) * h^2) = (4 * (s+d+4)) * h^2 := by ring
    _ ≤ ((s+4) * (d+4)) * (f*g)^2 :=
      Nat.mul_le_mul hcoeff (Nat.pow_le_pow_left hh 2)
    _ = ((s+4)*f^2) * ((d+4)*g^2) := by ring
    _ ≤ (4*(2^s)^2) * (4*(2^r)^2) := Nat.mul_le_mul hs hd
    _ = 4 * (4*(2^(s+r))^2) := by rw [pow_add]; ring

/-- Bound all branches together. A nonempty slice must satisfy the
entire selected constraint on the newly exposed coordinates. -/
theorem split_density (S : α → Prop) [DecidablePred S]
    (a : ι → α → ℝ) (b : ι → ℝ) (k : ι) (hS : ∀ j, S j ↔ a k j ≠ 0)
    (hs : 2 ≤ Fintype.card {j // S j}) (B : ℕ)
    (hB : ∀ d : ι → ℝ, (B+4) * (hits (restrict (fun j => ¬ S j) a) d).card^2 ≤
      4 * (2 ^ Fintype.card {j // ¬ S j})^2) :
    (Fintype.card {j // S j} + B + 4) * (hits a b).card^2 ≤ 4 * (2 ^ Fintype.card α)^2 := by
  let c := restrict (fun j => ¬ S j) a
  let f (u : {j // S j} → Bool) := (hits c (moved S a b u)).card
  let A := univ.filter (fun u => f u ≠ 0)
  have hzero (v : {j // ¬ S j} → Bool) : value (c k) v = 0 := by
    apply sum_eq_zero
    intro j _
    have hz : a k j = 0 := by
      by_contra h
      exact j.property ((hS _).mpr h)
    simp [c,restrict,hz]
  have hA := support_bound (restrict S a k) (fun j => (hS _).mp j.property) (b k) A (by
    intro u hu
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (Finset.mem_filter.mp hu).2)
    have h := (mem_hits _ _ _).mp hv k
    rwa [hzero,add_zero] at h) hs
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image univ f univ_nonempty
  have hcard : (hits a b).card ≤ A.card * f w := by
    calc
      (hits a b).card = ∑ u, f u := card_split S a b
      _ = ∑ u ∈ A, f u := (sum_subset (subset_univ _) (by
          intro u _ h
          by_contra hn
          exact h (mem_filter.mpr ⟨mem_univ _,hn⟩))).symm
      _ ≤ A.card * f w := by
        simpa using (sum_le_card_nsmul A f (f w) (fun u _ => hw u (mem_univ _)))
  have hadd : Fintype.card {j // S j} + Fintype.card {j // ¬ S j} = Fintype.card α := by
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le S)]
  have h := combine hA (hB (moved S a b w)) hcard
  rwa [hadd] at h

end
end GJ
