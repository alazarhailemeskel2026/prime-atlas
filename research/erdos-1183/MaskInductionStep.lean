import MaskInduction

/-!
# Bounding a persistent progression step

Record only the decisions on atoms of weight at least 2g. All ideals
with the same record have weights differing by at most 2g times the
support size. A longer step would therefore inject the progression
into the set of records.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedPoset
open scoped Classical
noncomputable section

namespace MaskInduction
namespace Factor

variable (F : MaskInduction.Factor) {g : ℕ} {c : Scale}

theorem atoms_lt : Fintype.card F.H.carrier < F.z := by
  rw [z, supp_card]
  exact (support_bounds F.H.weight F.H.positive).1

theorem step_le (_hg : 0 < g)
    (hh : ((univ : Finset F.H.carrier).filter fun x => 2*g ≤ F.H.weight x).card < c.K)
    (hl : c.threshold ≤ F.l) : F.d ≤ 2*g*F.z := by
  let V := (univ : Finset F.H.carrier).filter fun x => 2*g ≤ F.H.weight x
  obtain ⟨a, hd, hsub, _⟩ := F.natural
  let S := WeightEqual.prog a F.d F.l
  have hex : ∀ u : ℕ, ∃ J : Finset F.H.carrier, u ∈ S → mass F.H.weight J = u := by
    intro u
    by_cases hu : u ∈ S
    · obtain ⟨J, _, e⟩ := mem_image.mp (hsub hu)
      exact ⟨J, fun _ => e⟩
    · exact ⟨∅, fun h => (hu h).elim⟩
  choose J hJ using hex
  let code := fun u => J u ∩ V
  have gap (u : ℕ) (hu : u ∈ S) :
      mass F.H.weight (code u) ≤ u ∧ u ≤ mass F.H.weight (code u) + 2*g*F.z := by
    have he := sum_sdiff (show code u ⊆ J u from inter_subset_left) (f := F.H.weight)
    have hbound : mass F.H.weight (J u \ code u) ≤ 2*g*F.z := by
      calc
        _ ≤ ∑ _x ∈ J u \ code u, 2*g := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hx,hno⟩ := mem_sdiff.mp hx
          apply le_of_not_gt
          intro hgt
          exact hno (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _,hgt.le⟩⟩)
        _ ≤ _ := by
          rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
          exact Nat.mul_le_mul_left _ ((card_le_univ _).trans F.atoms_lt.le)
    have hu' := hJ u hu
    unfold mass at *
    omega
  by_contra! hbig
  have distinct (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (e : code u = code v) :
      ¬ u < v := by
    intro hlt
    have hle := WeightEqual.prog_spacing hu hv hlt
    have hlo := (gap u hu).1
    rw [e] at hlo
    have hhi := (gap v hv).2
    omega
  have hle : S.card ≤ V.powerset.card := by
    apply card_le_card_of_injOn code
    · exact fun _ _ => mem_powerset.mpr inter_subset_right
    · intro u hu v hv e
      exact le_antisymm (le_of_not_gt (distinct v u hv hu e.symm))
        (le_of_not_gt (distinct u v hu hv e))
  change V.card < c.K at hh
  rw [card_powerset] at hle
  unfold S at hle
  rw [WeightEqual.prog_card _ hd] at hle
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show V.card < c.K+2 by omega)).not_ge (hl.trans hle)

end Factor
#print axioms Factor.step_le
end MaskInduction
