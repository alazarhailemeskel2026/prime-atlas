import PilotRegular
import PilotRegularCarleson
import PilotRegularIncidence

/-!
# From length bounds to the weighted packing inequality

The interval family J may have repetitions. We allow the shifted sets K
to be arbitrary subsets of the concentric triples. They are charged the
global incidence count, while the Carleson hypothesis only involves the
original intervals. For the application, K consists of individual
translates of the corresponding intervals by at most their lengths.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open PilotTransfer

variable {α : Type} {T : Finset α} {J K : α → Finset ℤ}
  {F G : Profile → ℝ} {P : Profile} {r : ℕ} {a b : ℤ} {C : ℝ}

/-- Shifted supports fitted into the triples of nonempty intervals. -/
def InTriples (T : Finset α) (J K : α → Finset ℤ) : Prop :=
  ∀ i ∈ T, ∃ u v, u ≤ v ∧ J i = Icc u v ∧ K i ⊆ triple u v

theorem RegularAt.one_le (hg : RegularAt F G r P) (z : ℤ) : 1 ≤ orbit G P z :=
  (hg.one z).trans (hg.dominates z)

/-- At most three times the local regularity constant is lost on the
shifted power sum. -/
theorem Carleson.shifted_power (hc : Carleson T J C)
    (hg : RegularAt F G r P) (hJ : ∀ i ∈ T, J i ⊆ Icc a b) (hk : InTriples T J K) :
    (∑ i ∈ T, ∑ z ∈ K i, orbit G P z ^ r) ≤
      18 * C * ∑ z ∈ Icc a b, orbit G P z ^ r := by
  let g := fun z => orbit G P z ^ r
  have hn : ∀ z, 0 ≤ g z := fun z => pow_nonneg (zero_le_one.trans (hg.one_le z)) r
  have sel (i : α) : ∃ y, i ∈ T → y ∈ J i ∧ ∀ z ∈ J i, g y ≤ g z := by
    by_cases hi : i ∈ T
    · obtain ⟨u, v, huv, he, _⟩ := hk i hi
      have hne : (J i).Nonempty := ⟨u, by rw [he]; exact mem_Icc.mpr ⟨le_rfl, huv⟩⟩
      obtain ⟨y, hy⟩ := exists_min_image (J i) g hne
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose y hy using sel
  have hsum (i : α) (hi : i ∈ T) : (∑ z ∈ K i, g z) ≤ 18 * ((J i).card * g (y i)) := by
    obtain ⟨u, v, huv, he, hsub⟩ := hk i hi
    have hymem := (hy i hi).1
    rw [he] at hymem ⊢
    have hr : (∑ z ∈ triple u v, g z) ≤ 6 * g (y i) * (triple u v).card :=
      hg.interval _ _ _ (subset_triple u v hymem)
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hn z))
    rw [card_triple huv] at hr
    push_cast at hr
    linarith only [hr]
  have hw := hc.embed hJ g (fun i => g (y i)) (fun z _ => hn z) (fun i hi => (hy i hi).2)
  apply le_trans (sum_le_sum hsum)
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (by norm_num)

/-- Full analytic part of the packing inequality, for any numerical D
with D^r equal to the exponential loss in the length bound. -/
theorem pack (hg : RegularAt F G r P) (hr : 0 < r) (hab : a ≤ b)
    (hJ : ∀ i ∈ T, J i ⊆ Icc a b) (hk : InTriples T J K)
    {d D : ℝ} (hd : 0 ≤ d) (hD : 0 < D)
    (hc : Carleson T J (196 * D ^ r))
    (ht : (∑ i ∈ T, ((K i).card : ℝ)) ≤ 4*(d+1)*(Icc a b).card) :
    (∑ i ∈ T, ∑ z ∈ K i, orbit G P z) ≤
      21172*(d+1)*D * ∑ z ∈ Icc a b, orbit G P z := by
  obtain ⟨y, hy, hmin⟩ := exists_min_image (Icc a b) (orbit G P)
    ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hm : 0 < orbit G P y := zero_lt_one.trans_le (hg.one_le y)
  have hU : (Icc a b).card * orbit G P y ≤ ∑ z ∈ Icc a b, orbit G P z := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hmin
  have hP := (hc.shifted_power hg hJ hk).trans
    (mul_le_mul_of_nonneg_left (hg.interval a b y hy) (by positivity))
  exact packing_arithmetic r hd (Nat.cast_nonneg _) hD hm hU ht hP
    (incidence T K hr (mul_pos hD hm).le (fun z => zero_le_one.trans (hg.one_le z)))

#print axioms Carleson.shifted_power
#print axioms pack
end PilotRegular
