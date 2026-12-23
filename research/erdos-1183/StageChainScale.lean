import StageChainTilt
import StageChainChoice

/-!
# Deferrals with prescribed responsible rows

Deleting no past factors is the zero-threshold case of the terminal
estimate. Every row receives its charge once regardless of which pivot
inside its support was responsible. The conclusion is an integer count
over the allowed sign assignments. It applies also to a subset selected
by the identity of the responsible row.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns

variable {V I β : Type} [LinearOrder V] [Fintype V]
  {P : Stage V I ℝ} {t : Plan V} {D : I → Plan V}
  {A E : Finset (Config V)} {g : Decision V} {q : V → β} {τ : ℝ} {v : V}

def price (P : Stage V I ℝ) (D : I → Plan V) (q : V → β) (τ : ℝ) (i : I) : ℝ :=
  rowCharge (P.row i) (D i) / 2 * penalty q τ (supp P i)

omit [LinearOrder V] in
theorem price_nonneg (P : Stage V I ℝ) (D : I → Plan V) (q : V → β) (τ : ℝ)
    (i : I) : 0 ≤ price P D q τ i :=
  mul_nonneg (div_nonneg (charge_nonneg _ _) (by norm_num)) (penalty_pos _ _ _).le

omit [Fintype V] in
theorem Moments.no_past (M : Moments A g q τ) (hE : E ⊆ A)
    {a : V → ℝ} (ha : Bounded a) (S : Finset V) :
    ∑ x ∈ E, gain g a S x ≤ penalty q τ S * A.card := by
  have h0 : Bounded (fun _ : V => 0) := fun _ => by norm_num
  simpa [gain] using M.terminal hE h0 ha ∅ S

theorem at_rows (H : Intro P t D) (M : Moments A (P.keep t) q τ)
    (hE : E ⊆ A) (F : Finset I) (hm : ∀ i ∈ F, i ∈ P.priority)
    (h : ∀ x ∈ E, ∃ i ∈ F, Responsible P t x v i) :
    (E.card : ℝ) ≤ (∑ i ∈ F with v ∈ supp P i, price P D q τ i) * A.card := by
  let J := F.filter fun i => v ∈ supp P i
  let p := fun i => Active (P.row i) (D i) (P.keep t)
  have hc : ∀ x ∈ E, ∃ i ∈ J, p i x := by
    intro x hx
    obtain ⟨i,hi,hr⟩ := h x hx
    exact ⟨i,mem_filter.mpr ⟨hi,hr.row.2⟩,
      (hr.witness H.sorted (H.inside i (hm i hi)) (H.cover i (hm i hi))).1⟩
  rw [sum_mul]
  calc
    _ = ∑ _x ∈ E, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ J, ∑ _x ∈ part E (p i), (1:ℝ) :=
      sum_cover E J p hc (fun _ => 1) (fun _ _ => zero_le_one)
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro i hi
      have hn := inside_nodup (H.inside i (hm i (mem_filter.mp hi).1)) H.sorted.nodup
      rw [price,mul_assoc]
      refine sum_active (P.row i) (D i) _ hn E (fun _ => 1)
        (fun _ _ => zero_le_one) (mul_nonneg (penalty_pos _ _ _).le (Nat.cast_nonneg _)) ?_
      intro a ha
      simpa only [one_mul] using M.no_past hE ha (supp P i)

variable [DecidableEq I]

def group (P : Stage V I ℝ) (m : I → ℕ) (s : ℕ) : Finset I :=
  P.priority.toFinset.filter fun i => m i = s

omit [LinearOrder V] [Fintype V] in
theorem group_mem {m : I → ℕ} {s : ℕ} {i : I} :
    i ∈ group P m s ↔ i ∈ P.priority ∧ m i = s := by
  simp [group]

def caused (P : Stage V I ℝ) (t : Plan V) (A : Finset (Config V)) (v : V)
    (m : I → ℕ) (s : ℕ) :=
  part A (fun x => ∃ i, Responsible P t x v i ∧ m i = s)

theorem at_scale (H : Intro P t D) (M : Moments A (P.keep t) q τ)
    (v : V) (m : I → ℕ) (s : ℕ) :
    ((caused P t A v m s).card : ℝ) ≤
      (∑ i ∈ group P m s with v ∈ supp P i, price P D q τ i) * A.card := by
  apply at_rows H M (fun _ hx => (part_mem.mp hx).1) _ (fun _ hi => (group_mem.mp hi).1)
  intro x hx
  obtain ⟨i,hr,hi⟩ := (part_mem.mp hx).2
  exact ⟨i,group_mem.mpr ⟨hr.row.1,hi⟩,hr⟩

#print axioms at_rows
#print axioms at_scale

end StageChain
