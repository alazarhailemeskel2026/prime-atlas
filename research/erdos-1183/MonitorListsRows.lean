import MonitorListsPlan

/-!
# The separated product on an admissible list

The head is the last record added. Occurrences are pairs of a record and a
class, so distinct records need not assign the same factor to a class.
Keep the oldest occurrence of each class, and prove the retained product
bound for every assignment of current factors in the interval [0,2].
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists.System
variable {α β : Type} (D : MonitorLists.System α β)

def fresh (w : α) (l : List α) : Finset (α × β) :=
  (D.labels w \ D.used l).image (fun b => (w,b))

def row : List α → Finset (α × β)
  | [] => ∅
  | w :: l => D.fresh w l ∪ row l

theorem mem_fresh {w : α} {l : List α} {x : α × β} :
    x ∈ D.fresh w l ↔ x.1 = w ∧ x.2 ∈ D.labels w ∧ x.2 ∉ D.used l := by
  obtain ⟨v,b⟩ := x
  simp only [fresh, mem_image, Prod.mk.injEq, mem_sdiff]
  constructor
  · rintro ⟨a,ha,h,rfl⟩
    exact ⟨h.symm,ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨b,ha,h.symm,rfl⟩

theorem source {l : List α} {x : α × β} (h : x ∈ D.row l) :
    x.1 ∈ l ∧ x.2 ∈ D.labels x.1 := by
  induction l with
  | nil => simp [row] at h
  | cons w l ih =>
    rw [row,mem_union] at h
    rcases h with h | h
    · obtain ⟨he,hb,_⟩ := D.mem_fresh.mp h
      rw [he]
      exact ⟨List.mem_cons_self,hb⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

theorem used_class {l : List α} {x : α × β} (h : x ∈ D.row l) :
    x.2 ∈ D.used l := by
  obtain ⟨hw,hb⟩ := D.source h
  exact mem_biUnion.mpr ⟨x.1,List.mem_toFinset.mpr hw,hb⟩

theorem separated (l : List α) :
    Set.InjOn Prod.snd (↑(D.row l) : Set (α × β)) := by
  induction l with
  | nil => simp [row]
  | cons w l ih =>
    intro x hx y hy he
    change x.2 = y.2 at he
    change x ∈ D.row (w :: l) at hx
    change y ∈ D.row (w :: l) at hy
    rw [row,mem_union] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Prod.ext ((D.mem_fresh.mp hx).1.trans (D.mem_fresh.mp hy).1.symm) he
    · exact ((D.mem_fresh.mp hx).2.2 (he.symm ▸ D.used_class hy)).elim
    · exact ((D.mem_fresh.mp hy).2.2 (he ▸ D.used_class hx)).elim
    · exact ih hx hy he

theorem row_length {l : List α} (hv : MonitorLists.valid D.step l) :
    (D.row l).card ≤ l.length * D.m := by
  rw [← card_image_of_injOn (D.separated l)]
  refine (card_le_card ?_).trans (D.labels_count hv)
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact D.used_class hx

theorem disjoint_new (w : α) (l : List α) : Disjoint (D.fresh w l) (D.row l) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  exact (D.mem_fresh.mp hx).2.2 (D.used_class hy)

def value (F : α × β → ℝ) (w : α) := ∏ b ∈ D.labels w, F (w,b)

structure Factors (F : α × β → ℝ) : Prop where
  lo : ∀ w ∈ D.U, ∀ b ∈ D.labels w, 0 ≤ F (w,b)
  hi : ∀ w ∈ D.U, ∀ b ∈ D.labels w, F (w,b) ≤ 2

variable {F : α × β → ℝ}

theorem fresh_bound (hf : D.Factors F) {w : α} {l : List α} (hw : w ∈ D.step l) :
    D.value F w ≤ (∏ x ∈ D.fresh w l, F x) * 8 := by
  obtain ⟨hU,_,hc⟩ := D.mem_step.mp hw
  have inj : Function.Injective (fun b : β => (w,b)) := fun _ _ h => congrArg Prod.snd h
  rw [fresh,prod_image inj.injOn]
  let G := fun b => F (w,b)
  have hprod : (∏ b ∈ D.labels w ∩ D.used l, G b) ≤ (8:ℝ) := by
    calc
      _ ≤ ∏ _b ∈ D.labels w ∩ D.used l, (2:ℝ) := by
        exact prod_le_prod (fun b hb => hf.lo w hU b (mem_inter.mp hb).1)
          (fun b hb => hf.hi w hU b (mem_inter.mp hb).1)
      _ = (2:ℝ) ^ (D.labels w ∩ D.used l).card := by simp
      _ ≤ (2:ℝ)^3 := pow_le_pow_right₀ (by norm_num) hc
      _ = 8 := by norm_num
  have hdiff : D.labels w \ (D.labels w ∩ D.used l) = D.labels w \ D.used l := by
    ext b
    simp only [mem_sdiff,mem_inter]
    tauto
  have e : (∏ b ∈ D.labels w \ (D.labels w ∩ D.used l), G b) *
      (∏ b ∈ D.labels w ∩ D.used l, G b) = D.value F w :=
    prod_sdiff inter_subset_left
  rw [hdiff] at e
  rw [← e]
  exact mul_le_mul_of_nonneg_left hprod (prod_nonneg fun b hb =>
    hf.lo w hU b (mem_sdiff.mp hb).1)

theorem row_lower (hf : D.Factors F) {l : List α} (hv : MonitorLists.valid D.step l)
    {a : ℝ} (ha : 0 < a) (hmin : ∀ w ∈ l, a ≤ D.value F w) :
    (a/8)^l.length ≤ ∏ x ∈ D.row l, F x := by
  induction l with
  | nil => simp [row]
  | cons w l ih =>
    rw [MonitorLists.valid] at hv
    have h : a/8 ≤ ∏ x ∈ D.fresh w l, F x := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
      exact (hmin w List.mem_cons_self).trans (D.fresh_bound hf hv.2)
    rw [row,prod_union (D.disjoint_new w l),List.length_cons,pow_succ']
    exact mul_le_mul h (ih hv.1 (fun x hx => hmin x (List.mem_cons_of_mem _ hx)))
      (by positivity) ((by positivity : 0 ≤ a/8).trans h)

#print axioms separated
#print axioms row_length
#print axioms row_lower
end MonitorLists.System
