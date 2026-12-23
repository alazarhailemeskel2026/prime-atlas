import SentinelSwapWeights

/-!
# Avoidance with pins and the joint presence bound

The deletion estimate is proved by induction on the size of the forbidden
family, using resampling away from the neighbors of the next event. This
also proves that every allowed prescription has positive probability.
The two-copy estimate deletes neighbors of one selected support at a time.
The other selected supports are disjoint from that support, so their
presence constraints survive resampling.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelSwap.System
open Real Finset
open scoped Classical

variable {V G E : Type} [Fintype V] [Fintype G]
variable {L : System V G E} {F : Finset E} {w : E → ℝ} {c τ : ℝ}

private theorem deletion_factor {z : ℝ} (hz : 0 ≤ z) (hle : z ≤ 1 / 2) :
    1 ≤ exp (2 * z) * (1 - z) := by
  calc
    1 ≤ (2 * z + 1) * (1 - z) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith)

private theorem fixed_step (H : Finset E) (a : E) (J : Finset V) (s : Word V G)
    (z : ℝ) (hz : 0 ≤ z) (hle : z ≤ 1 / 2)
    (hp : (((L.fixed H J s).filter (L.bad a)).card : ℝ) ≤ z * (L.fixed H J s).card) :
    ((L.fixed H J s).card : ℝ) ≤ exp (2 * z) * (L.fixed (insert a H) J s).card := by
  have he : (L.fixed H J s).filter (fun x => ¬ L.bad a x) =
      L.fixed (insert a H) J s := by
    ext x
    simp only [mem_filter, mem_fixed, Avoid, forall_mem_insert, and_comm, and_left_comm]
  have hsum := filter_card_add_filter_neg_card_eq_card (s := L.fixed H J s) (L.bad a)
  rw [he] at hsum
  have hlo : (1 - z) * (L.fixed H J s).card ≤ (L.fixed (insert a H) J s).card := by
    have hsum' := congrArg (Nat.cast : ℕ → ℝ) hsum
    rw [Nat.cast_add] at hsum'
    linarith
  calc
    _ ≤ exp (2*z) * (1-z) * (L.fixed H J s).card :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (deletion_factor hz hle)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo (exp_pos _).le

namespace Hyp
variable [AddGroup G] (h : L.Hyp F w c τ)
include h

/-- Deletion with all pins retained. Applied to a nonnegative numerator,
this is the denominator comparison in `sentinels:deletion`. -/
theorem deletion (J : Finset V) (s : Word V G) (H : Finset E)
    (hh : H ⊆ F) (hl : L.Light H J) :
    ∀ D ⊆ H, ((L.fixed D J s).card : ℝ) ≤
      exp (2 * ∑ b ∈ H \ D, charge w b) * (L.fixed H J s).card := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    intro D hd
    by_cases he : H ⊆ D
    · have heq := Subset.antisymm hd he
      subst D
      simp
    obtain ⟨a, ha, haD⟩ := exists_of_ssubset (show D ⊂ H from ⟨hd, he⟩)
    let K := H.erase a
    have hk : K ⊆ H := erase_subset _ _
    have hkd : D ⊆ K := fun b hb =>
      mem_erase.mpr ⟨fun he => haD (he ▸ hb), hd hb⟩
    have hkF := hk.trans hh
    have ihk := ih K (erase_ssubset ha) hkF (hl.mono hk Subset.rfl)
    have hfar : L.far K a ⊆ K := filter_subset _ _
    let d := 2 * ∑ b ∈ K \ L.far K a, charge w b
    have hdle : d ≤ 4 * ((L.supp a).card * τ) := by
      dsimp [d]
      have ht := h.tpos
      have hn : 0 ≤ (L.supp a).card * τ := by positivity
      linarith [h.far_budget hkF a]
    have hbad : (((L.fixed K J s).filter (L.bad a)).card : ℝ) ≤
        charge w a * (L.fixed K J s).card := by
      have hmon := filter_subset_filter (L.bad a) (L.fixed_antitone hfar J s)
      calc
        _ ≤ (((L.fixed (L.far K a) J s).filter (L.bad a)).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hmon)
        _ ≤ _ := L.isolated_bad a _ J s (hl a ha) (fun _ hb => (mem_filter.mp hb).2)
        _ ≤ Fintype.card G * prob (world V G) (L.Present a) *
            (exp d * (L.fixed K J s).card) :=
          mul_le_mul_of_nonneg_left (ihk _ hfar)
            (mul_nonneg (Nat.cast_nonneg _) (prob_nonneg _ _))
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h.cost a (hh ha) d hdle) (Nat.cast_nonneg _)
    have hstep := fixed_step K a J s (charge w a) (exp_pos _).le
      (h.small_charge a (hh ha)) hbad
    have heq : insert a K = H := insert_erase ha
    rw [heq] at hstep
    refine (ihk D hkd).trans ((mul_le_mul_of_nonneg_left hstep (exp_pos _).le).trans_eq ?_)
    have heD : H \ D = insert a (K \ D) := by
      rw [← insert_sdiff_of_notMem K haD, heq]
    have hn : a ∉ K \ D := fun hm => notMem_erase a H (mem_sdiff.mp hm).1
    rw [heD, sum_insert hn, ← mul_assoc, ← exp_add, mul_add, add_comm]

theorem fixed_nonempty (J : Finset V) (s : Word V G) (H : Finset E)
    (hh : H ⊆ F) (hl : L.Light H J) : (L.fixed H J s).Nonempty := by
  have h0 : (L.fixed ∅ J s).Nonempty := ⟨s, by simp [Avoid, Pins]⟩
  have hp := (card_pos_real h0).trans_le (h.deletion J s H hh hl ∅ (empty_subset _))
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/-- Event form of the deletion inequality, for arbitrary additional tests. -/
theorem deletion_prob (J : Finset V) (s : Word V G) (H : Finset E)
    (hh : H ⊆ F) (hl : L.Light H J) (D : Finset E) (hd : D ⊆ H)
    (P : Word V G → Prop) :
    prob (L.fixed H J s) P ≤
      exp (2 * ∑ b ∈ H \ D, charge w b) * prob (L.fixed D J s) P := by
  have hH := card_pos_real (h.fixed_nonempty J s H hh hl)
  have hD := card_pos_real (h.fixed_nonempty J s D (hd.trans hh) (hl.mono hd Subset.rfl))
  have hm := card_le_card (filter_subset_filter P (L.fixed_antitone hd J s))
  unfold prob
  rw [← mul_div_assoc, div_le_div_iff₀ hH hD, mul_assoc, mul_left_comm]
  exact mul_le_mul (Nat.cast_le.mpr hm) (h.deletion J s H hh hl D hd)
    hD.le (Nat.cast_nonneg _)

theorem good_nonempty (H : Finset E) (hh : H ⊆ F) : (L.good H).Nonempty := by
  simpa only [fixed_empty] using h.fixed_nonempty ∅ (fun _ => 0) H hh (by simp [Light])

theorem good_deletion (H : Finset E) (hh : H ⊆ F) (D : Finset E) (hd : D ⊆ H) :
    ((L.good D).card : ℝ) ≤ exp (2 * ∑ b ∈ H \ D, charge w b) * (L.good H).card := by
  simpa only [fixed_empty] using h.deletion ∅ (fun _ => 0) H hh (by simp [Light]) D hd

private theorem pair_deletion (J : Finset V) (s : Word V G) (H : Finset E)
    (hh : H ⊆ F) (hl : L.Light H J) (D : Finset E) (hd : D ⊆ H) :
    ((L.fixed D J s ×ˢ L.good D).card : ℝ) ≤
      exp (4 * ∑ b ∈ H \ D, charge w b) * (L.fixed H J s ×ˢ L.good H).card := by
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul (h.deletion J s H hh hl D hd) (h.good_deletion H hh D hd)
    (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, ← add_mul]
  norm_num

/-- Simultaneous presence for a disjoint selected family X. H is the family
of avoidance conditions that remain imposed on both copies. -/
private theorem joint_count (J : Finset V) (s : Word V G) (X : Finset E)
    (hx : X ⊆ F) (hlx : L.Light X J) (hs : L.Separated X) :
    ∀ H ⊆ F, L.Light H J →
    (((L.fixed H J s ×ˢ L.good H).filter (L.Active X)).card : ℝ) ≤
      exp (-7 * (∑ a ∈ X, w a) / 8) * (L.fixed H J s ×ˢ L.good H).card := by
  induction X using Finset.induction_on with
  | empty =>
    intro H _ _
    simp only [sum_empty, mul_zero, zero_div, exp_zero, one_mul]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  | @insert a X ha ih =>
    intro H hh hl
    have haX : a ∈ insert a X := mem_insert_self _ _
    have hsX : X ⊆ insert a X := subset_insert _ _
    have hsep : L.Separated X := fun b hb d hd => hs b (hsX hb) d (hsX hd)
    have had : ∀ b ∈ X, Disjoint (L.supp a) (L.supp b) :=
      fun b hb => hs a haX b (hsX hb) (fun he => ha (he.symm ▸ hb))
    let D := L.far H a
    have hd : D ⊆ H := filter_subset _ _
    have hdis : ∀ b ∈ D, Disjoint (L.supp a) (L.supp b) :=
      fun _ hb => (mem_filter.mp hb).2
    have hmon := filter_subset_filter (L.Active (insert a X)) (product_subset_product
      (L.fixed_antitone hd J s) (L.good_antitone hd))
    let d := 4 * ∑ b ∈ H \ D, charge w b
    have hdle : d ≤ 4 * ((L.supp a).card * τ) :=
      mul_le_mul_of_nonneg_left (h.far_budget hh a) (by norm_num)
    let t := -7 * (∑ b ∈ X, w b) / 8
    let N := (Fintype.card G : ℝ) * prob (world V G) (L.Present a)
    have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (prob_nonneg _ _)
    let M := ((L.fixed H J s ×ˢ L.good H).card : ℝ)
    calc
      _ ≤ (((L.fixed D J s ×ˢ L.good D).filter (L.Active (insert a X))).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hmon)
      _ ≤ _ := L.isolated_count a D D X J s (hlx a haX) hdis hdis had
      _ ≤ N * (exp t * (exp d * M)) := by
        apply mul_le_mul_of_nonneg_left _ hN
        refine (ih (hsX.trans hx) (hlx.mono hsX Subset.rfl) hsep D (hd.trans hh)
          (hl.mono hd Subset.rfl)).trans ?_
        exact mul_le_mul_of_nonneg_left (h.pair_deletion J s H hh hl D hd) (exp_pos _).le
      _ = N * exp d * exp t * M := by ring
      _ ≤ charge w a * exp t * M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h.cost a (hx haX) d hdle) (exp_pos _).le)
        (Nat.cast_nonneg _)
      _ = _ := by
        unfold charge
        rw [← exp_add, sum_insert ha]
        dsimp [t, M]
        ring_nf

theorem active_bound (J : Finset V) (s : Word V G) (H : Finset E)
    (hh : H ⊆ F) (hl : L.Light H J) :
    L.ActiveBound H w (L.fixed H J s ×ˢ L.good H) := by
  intro X hx hs
  have hpair := (h.fixed_nonempty J s H hh hl).product (h.good_nonempty H hh)
  exact (div_le_iff₀ (card_pos_real hpair)).mpr
    (h.joint_count J s X (hx.trans hh) (hl.mono hx Subset.rfl) hs H hh hl)

#print axioms deletion
#print axioms fixed_nonempty
#print axioms deletion_prob
#print axioms active_bound
end Hyp
end SentinelSwap.System
end
