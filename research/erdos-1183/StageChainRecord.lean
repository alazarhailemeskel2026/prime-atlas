import StageChainVisit

/-!
# Weighted union bounds for active signing witnesses

A table entry read on actual outputs is a gain with coefficients in
[-1,1] on the full row support. This section keeps an extra arbitrary
nonnegative weight on configurations and proves the charge estimate for
one active row under that weight. The later induction uses the weight
to retain the factors already recorded at earlier choices.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns

variable {Ω V ι : Type}

def part (A : Finset Ω) (p : Ω → Prop) := A.filter p

theorem part_mem {A : Finset Ω} {p : Ω → Prop} {x : Ω} :
    x ∈ part A p ↔ x ∈ A ∧ p x := mem_filter

theorem sum_cover (A : Finset Ω) (F : Finset ι) (p : ι → Ω → Prop)
    (h : ∀ x ∈ A, ∃ i ∈ F, p i x)
    (f : Ω → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x) :
    ∑ x ∈ A, f x ≤ ∑ i ∈ F, ∑ x ∈ part A (p i), f x := by
  unfold part
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨i,hi,hp⟩ := h x hx
  calc
    f x = (if p i x then f x else 0) := (if_pos hp).symm
    _ ≤ _ := single_le_sum (f := fun j => if p j x then f x else 0) (fun j _ => by
      change 0 ≤ (if p j x then f x else 0)
      split
      · exact hf x hx
      · exact le_rfl) hi

theorem sum_cover_two {ι' : Type} (A : Finset Ω) (F : Finset ι) (G : Finset ι')
    (p : ι → Ω → Prop) (q : ι' → Ω → Prop)
    (h : ∀ x ∈ A, (∃ i ∈ F, p i x) ∨ ∃ j ∈ G, q j x)
    (f : Ω → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x) :
    ∑ x ∈ A, f x ≤
     (∑ i ∈ F, ∑ x ∈ part A (p i), f x) + ∑ j ∈ G, ∑ x ∈ part A (q j), f x := by
  unfold part
  simp_rw [sum_filter]
  rw [sum_comm (s := F),sum_comm (s := G),← sum_add_distrib]
  refine sum_le_sum ?_
  intro x hx
  have hstep {κ : Type} (H : Finset κ) (r : κ → Ω → Prop) :
      (0 ≤ ∑ i ∈ H, if r i x then f x else 0) ∧
      ((∃ i ∈ H, r i x) → f x ≤ ∑ i ∈ H, if r i x then f x else 0) := by
    have ha (i : κ) (_ : i ∈ H) : 0 ≤ (if r i x then f x else 0) := by
      split
      · exact hf x hx
      · exact le_rfl
    refine ⟨sum_nonneg ha, ?_⟩
    rintro ⟨i,hi,hp⟩
    exact (if_pos hp : (if r i x then f x else 0) = f x).symm.le.trans (single_le_sum ha hi)
  obtain ⟨hp,hp'⟩ := hstep F p
  obtain ⟨hq,hq'⟩ := hstep G q
  rcases h x hx with h|h
  · exact le_add_of_le_of_nonneg (hp' h) hq
  · exact le_add_of_nonneg_of_le hp (hq' h)

def Bounded (a : V → ℝ) : Prop := ∀ v, -1 ≤ a v ∧ a v ≤ 1

variable [Fintype V] [LinearOrder V] {r : Row V ℝ} {d : Plan V}

/-- Extend a table product to its full row by zeros on untested sites. -/
theorem full_product {e : Entry V} (hn : d.sites.Nodup) (he : e ∈ r.table d []) :
    ∃ a, Bounded a ∧ ∀ g x, weight r g x e = gain g a (rowSupport r) x := by
  rcases e with ⟨v,G,ss⟩
  have hn' := table_nodup (by simpa using hn) he
  obtain ⟨b,hb,hz,hg⟩ := weight_product r G ss hn'
  let T := G.reverse.flatten.toFinset
  let a := fun u => if u ∈ T then b u else 0
  refine ⟨a,?_,?_⟩
  · intro u
    by_cases hu : u ∈ T
    · simpa [a,hu] using hb u
    · simp [a,hu]
  intro g x
  change r.weight (G.map (List.map (output g x))) ss = _
  rw [hg]
  let U := rowSupport r
  let F := fun u => (1 + b u * Z g u x)
  calc
    _ = ∏ u ∈ U ∩ T, F u := by
      symm
      refine prod_subset inter_subset_right ?_
      intro u hu h
      have hs : r.support u = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h' => h (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h'⟩,hu⟩)
      simp [F,hz u hs]
    _ = ∏ u ∈ U, if u ∈ T then F u else 1 := by rw [← prod_filter,filter_mem_eq_inter]
    _ = _ := by
      refine prod_congr rfl ?_
      intro u _
      by_cases hu : u ∈ T <;> simp [a,F,hu]

omit [Fintype V] [LinearOrder V] in
theorem charge_nonneg (r : Row V ℝ) (d : Plan V) : 0 ≤ rowCharge r d :=
  div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (zero_le_one.trans r.initial)

/-- The constant here is half of the charge assigned to the corresponding
raw exclusion. The decision rule can depend arbitrarily on the signs. -/
theorem sum_active (r : Row V ℝ) (d : Plan V) (g : Decision V)
    (hn : d.sites.Nodup) (A : Finset (Config V)) (f : Config V → ℝ)
    (hf : ∀ x ∈ A, 0 ≤ f x) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ a, Bounded a → ∑ x ∈ A, f x * gain g a (rowSupport r) x ≤ C) :
    ∑ x ∈ part A (Active r d g), f x ≤ rowCharge r d / 2 * C := by
  let T := (r.table d []).toFinset
  let E := part A (Active r d g)
  let p := fun e x => r.cap / 2 < weight r g x e
  have hp : 0 < r.cap := zero_lt_one.trans_le r.initial
  have hp' : 0 < r.cap / 2 := by positivity
  have hall : ∀ x ∈ E, ∃ e ∈ T, p e x := by
    intro x hx
    obtain ⟨e,he,hw⟩ := (part_mem.mp hx).2
    exact ⟨e,List.mem_toFinset.mpr he,hw⟩
  have hentry (e : Entry V) (he : e ∈ T) :
      ∑ x ∈ part E (p e), f x ≤ C / (r.cap / 2) := by
    obtain ⟨a,ha,heq⟩ := full_product hn (List.mem_toFinset.mp he)
    have sub : part E (p e) ⊆ A := fun _ hx => (part_mem.mp (part_mem.mp hx).1).1
    rw [le_div_iff₀ hp',sum_mul]
    calc
      _ ≤ ∑ x ∈ part E (p e), f x * gain g a (rowSupport r) x := by
        refine sum_le_sum ?_
        intro x hx
        rw [← heq g x]
        exact mul_le_mul_of_nonneg_left (le_of_lt (part_mem.mp hx).2) (hf x (sub hx))
      _ ≤ ∑ x ∈ A, f x * gain g a (rowSupport r) x :=
        sum_le_sum_of_subset_of_nonneg sub fun x hx _ =>
          mul_nonneg (hf x hx) (gain_nonneg (fun v _ => ha v) g x)
      _ ≤ C := h a ha
  calc
    _ ≤ ∑ e ∈ T, ∑ x ∈ part E (p e), f x :=
      sum_cover E T p hall f (fun x hx => hf x (part_mem.mp hx).1)
    _ ≤ ∑ _ ∈ T, C / (r.cap / 2) := sum_le_sum hentry
    _ = (T.card : ℝ) * (C / (r.cap / 2)) := by simp
    _ ≤ ((r.table d []).length : ℝ) * (C / (r.cap / 2)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (List.toFinset_card_le _))
        (div_nonneg hc hp'.le)
    _ = _ := by
      unfold rowCharge
      rw [div_div_eq_mul_div,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
      ring

#print axioms sum_cover_two
#print axioms full_product
#print axioms sum_active

end StageChain
