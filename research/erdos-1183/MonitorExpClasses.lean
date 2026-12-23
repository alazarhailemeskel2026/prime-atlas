import MonitorExpDefs
import LocalDeletionConclusion

/-!
# Common class count across lengths, stages and orientations

The alphabet of class codes is local to the scale. At other scales it
can be much larger. We allow two choices of orientation, two choices of
amplitude, all lengths and earlier stages through m, and all three tiers
of the marker partition. The resulting index set is a single finite
catalogue covering the individual, list and late tests.
-/

set_option autoImplicit false
open Finset Real
open LocalDeletion.Marker.Data (Tier)
open scoped Classical
noncomputable section

namespace MonitorExp.Classes

variable {H : Type} {C : ℝ} {m n : ℕ}

theorem width (hm : 1 ≤ m) :
    logb 2 ((m:ℝ) + 2) ≤ 69 * (m:ℝ) ^ (0.03:ℝ) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at h
    linarith only [h]
  have hu : logb 2 (m:ℝ) ≤ 67 * (m:ℝ)^(0.03:ℝ) := by
    rw [logb,div_le_iff₀ (by linarith only [hl] : (0:ℝ) < log 2)]
    have h₁ := log_le_rpow_div hp.le (by norm_num : (0:ℝ)<0.03)
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.03)] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hl (rpow_nonneg hp.le (0.03:ℝ))
    linarith only [h₁,h₂,rpow_nonneg hp.le (0.03:ℝ)]

  have hr := one_le_rpow hh (by norm_num : (0:ℝ) ≤ 0.03)
  have hb : (m:ℝ) + 2 ≤ (2:ℝ)^2 * (m:ℝ) := by linarith
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hb).trans
  rw [logb_mul (by positivity) hp.ne',logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  push_cast
  linarith only [hu,hr]

/-- Forty spare polynomial factors permit additional bookkeeping
without changing C or the scale cutoff. -/
theorem count_power (hm : 1 ≤ m) (hn : (n:ℝ) ≤ 2 * (m:ℝ)^(0.25:ℝ))
    (hC : 3080 ≤ C) :
    (((m+2)^(n+40):ℕ):ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ)^(0.28:ℝ)) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl : 0 ≤ logb 2 ((m:ℝ)+2) :=
    logb_nonneg (by norm_num) (by linarith only [hh])
  have hn' : (n:ℝ) + 40 ≤ 42 * (m:ℝ)^(0.25:ℝ) := by
    linarith only [hn,one_le_rpow hh (by norm_num : (0:ℝ) ≤ 0.25)]
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
    ← logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity),logb_pow]
  push_cast
  refine (mul_le_mul hn' (width hm) hl (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← rpow_add hp,show (0.25:ℝ) + 0.03 = 0.28 by norm_num]
  exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)

/-- Order is length, earlier stage, tier, amplitude and orientation. -/
abbrev Index (H : Type) := ℕ × ℕ × Tier H × Bool × Bool

def tiers (A : Finset H) : Finset (Tier H) :=
  (A.image Tier.poor ∪ A.image Tier.supplied) ∪ {Tier.repeated}

def tags (A : Finset H) (m : ℕ) : Finset (Index H) :=
  range (m+1) ×ˢ range (m+1) ×ˢ tiers A ×ˢ univ ×ˢ univ

theorem mem_tags {A : Finset H} {k j : ℕ} {t : Tier H} {a b : Bool} :
    (k,j,t,a,b) ∈ tags A m ↔ k ≤ m ∧ j ≤ m ∧ t ∈ tiers A := by
  simp [tags,Nat.lt_succ_iff]

theorem poor {A : Finset H} {x : H} (hx : x ∈ A) : Tier.poor x ∈ tiers A :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx))

theorem supplied {A : Finset H} {x : H} (hx : x ∈ A) : Tier.supplied x ∈ tiers A :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx))

theorem repeated (A : Finset H) : Tier.repeated ∈ tiers A :=
  mem_union_right _ (mem_singleton_self _)

theorem tiers_le (A : Finset H) : (tiers A).card ≤ 2*A.card + 1 := by
  refine (card_union_le _ _).trans ?_
  rw [card_singleton,two_mul]
  exact Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) _

theorem tags_size (A : Finset H) (hm : 1 ≤ m)
    (ha : A.card ≤ (m+1) * (m+2)^n) :
    (tags A m).card ≤ (m+2)^(n+40) := by
  have ht : (tiers A).card ≤ (m+2)^(n+2) := by
    have h : A.card ≤ (m+2)^(n+1) := by
      rw [pow_succ,mul_comm]
      exact ha.trans (Nat.mul_le_mul_right _ (by omega))
    have h' : 1 ≤ (m+2)^(n+1) := show 0 < (m+2)^(n+1) by positivity
    calc
      _ ≤ 2*A.card + 1 := tiers_le A
      _ ≤ 3*(m+2)^(n+1) := by omega
      _ ≤ (m+2)*(m+2)^(n+1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [mul_comm,← pow_succ]
  have hh : 2*2 ≤ (m+2)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  simp only [tags,card_product,card_range,card_univ,Fintype.card_bool]
  calc
    _ ≤ (m+2) * ((m+2) * ((m+2)^(n+2) * (m+2)^2)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul ht hh))
    _ = (m+2)^(n+6) := by
      rw [← pow_add,← pow_succ',← pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem tags_count (A : Finset H) (hm : 1 ≤ m) (hn : (n:ℝ) ≤ 2 * (m:ℝ)^(0.25:ℝ))
    (hC : 3080 ≤ C) (ha : A.card ≤ (m+1) * (m+2)^n) :
    ((tags A m).card:ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ)^(0.28:ℝ)) :=
  ((Nat.cast_le (α := ℝ)).mpr (tags_size A hm ha)).trans (count_power hm hn hC)

/-- Any realized subset inherits the bound, even if its members
are encoded in another type. -/
theorem subset_count {α : Type} (F : Finset α) (f : α → Index H)
    (A : Finset H) (hm : 1 ≤ m) (hn : (n:ℝ) ≤ 2 * (m:ℝ)^(0.25:ℝ))
    (hC : 3080 ≤ C) (ha : A.card ≤ (m+1) * (m+2)^n)
    (ht : ∀ a ∈ F, f a ∈ tags A m) (hi : Set.InjOn f F) :
    (F.card:ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ)^(0.28:ℝ)) :=
  ((Nat.cast_le (α := ℝ)).mpr (card_le_card_of_injOn f ht hi)).trans (tags_count A hm hn hC ha)

#print axioms width
#print axioms tags_count
#print axioms subset_count
end MonitorExp.Classes
