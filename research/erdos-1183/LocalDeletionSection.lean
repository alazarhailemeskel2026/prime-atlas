import LocalDeletionConclusion

/-!
# Initial markers from the Section 13 incidence hypotheses

The input includes all distinct-letter ordinary words, with the regular
ones identified and their omitted positions specified. The remaining
words are represented by the eligible internal segments. A nonnegative
function e = o(m^0.975) allows the same logarithmic errors as the slow
record estimates. The conclusions include the simultaneous assignment,
the post-assignment incidence bounds and the supply after omissions.
No enumeration of the original geometric or matrix data is assumed
beyond the explicit count bounds below.
-/

set_option autoImplicit false
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data

open Scale

variable {L H W D : Type} [DecidableEq L] [Fintype W]
  {A : W → Word L H} {B : ℕ → H → ℝ} {S : D → Segment L}
  {p : Constants} {β ℓ : ℝ} {N : ℕ} {R : W → Prop} {e : ℕ → ℝ}

def repeatCost (p : Constants) (ℓ : ℝ) (n : ℕ) := 102/100 * p.c * n / ℓ

/-- R flags repeated fine projections with all coarser projections distinct.
The through-two bound includes omitted sites. All costs are in bits. -/
structure Slow (A : W → Word L H) (B : ℕ → H → ℝ) (R : W → Prop)
    (p : Constants) (ℓ : ℝ) (e : ℕ → ℝ) (N : ℕ) : Prop where
  large : ∀ i, N ≤ (A i).line.scale
  width : ∀ i, p.b * p.c * (A i).line.scale ≤ (A i).line.sites.card
  cap : ∀ i, (A i).line.sites.card ≤ (A i).line.scale
  low : ∀ n, N ≤ n → ∀ d, p.lower n ≤ B n d
  one : ∀ u n, N ≤ n → ((singles A u n).card:ℝ) ≤ bits (102/100 * p.c * n + e n)
  two : ∀ u v, u ≠ v → ∀ n, N ≤ n →
    ((pairs A u v n).card:ℝ) ≤ bits (2/100 * p.c * n + e n)
  fixed : ∀ n, N ≤ n → ∀ d u, ((bucket A n d u).card:ℝ) ≤ bits (B n d + e n)
  repeated : ∀ u n, N ≤ n →
    (((singles A u n).filter R).card:ℝ) ≤ bits (repeatCost p ℓ n + e n)

theorem Slow.words (h : Slow A B R p ℓ e N)
    (he : ∀ n, N ≤ n → e n ≤ remTerm n) : Words A B p N := by
  refine ⟨h.large,h.width,h.cap,h.low,?_,?_,?_⟩
  · intro u n
    rcases (singles A u n).eq_empty_or_nonempty with hz|⟨i,hi⟩
    · rw [hz,card_empty,Nat.cast_zero]
      exact (bits_pos _).le
    · have hn : N ≤ n := (mem_filter.mp hi).2 ▸ h.large i
      exact (h.one u n hn).trans (bits_mono (add_le_add le_rfl (he n hn)))
  · intro u v huv n
    rcases (pairs A u v n).eq_empty_or_nonempty with hz|⟨i,hi⟩
    · rw [hz,card_empty,Nat.cast_zero]
      exact (bits_pos _).le
    · have hn : N ≤ n := (mem_filter.mp (mem_filter.mp hi).1).2 ▸ h.large i
      exact (h.two u v huv n hn).trans (bits_mono (add_le_add le_rfl (he n hn)))
  · intro n d u
    rcases (bucket A n d u).eq_empty_or_nonempty with hz|⟨i,hi⟩
    · rw [hz,card_empty,Nat.cast_zero]
      exact (bits_pos _).le
    · have hn : N ≤ n := (mem_filter.mp hi).2.1 ▸ h.large i
      exact (h.fixed n hn d u).trans (bits_mono (add_le_add le_rfl (he n hn)))

theorem error_bound (he : e =o[atTop] (fun n : ℕ => remTerm n)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e n ≤ remTerm n := by
  apply eventually_atTop.1
  filter_upwards [he.def zero_lt_one] with n hn
  have hp : 0 ≤ remTerm n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg hp] at hn
  exact (le_abs_self _).trans hn

/-- Data used by the subsequent signing stages. -/
structure Conclusion (A : W → Word L H) (S : D → Segment L)
    (B : ℕ → H → ℝ) (R : W → Prop) (p : Constants) (β ℓ : ℝ) (e : ℕ → ℝ)
    (N : ℕ) (J : L → ℕ) (f : ∀ i, ↥(S i).keep → Fin (S i).M) : Prop
    extends Assignment A S B β J f where
  stages : ∀ n : ℕ, N ≤ n → balance n < target n
  word_late : ∀ i, (((A i).line.sites.filter fun u =>
    balance (A i).line.scale < J u).card:ℝ) ≤ (A i).line.sites.card * β
  row_late : ∀ i j, ((((S i).line (f i) j).sites.filter fun u =>
    balance (S i).scale < J u).card:ℝ) ≤ ((S i).line (f i) j).sites.card * β
  available : ∀ i, ¬ poor J (A i).line.scale (A i).line.sites →
    need (A i).line.scale - (A i).omitted.card ≤ (supply J (A i).line.scale (A i).anchors).card
  incidence : ∀ n, N ≤ n → ∀ u t, ((selected J A R n u t).card:ℝ) ≤
    bits (exponent B (repeatCost p ℓ) n t + e n)

def AtScale (p : Constants) (β ℓ : ℝ) (e : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ {L H W D : Type} [DecidableEq L] [Fintype L] [Fintype H] [Fintype W] [Fintype D]
    (A : W → Word L H) (S : D → Segment L) (B : ℕ → H → ℝ) (R : W → Prop)
    (pos : ∀ i, ↥(S i).keep ↪ ℕ),
    Slow A B R p ℓ e N → Segments S p N →
      ∃ (J : L → ℕ) (f : ∀ i, ↥(S i).keep → Fin (S i).M),
        Conclusion A S B R p β ℓ e N J f ∧
        ∀ i j, (f i j).val = (Partition.Cyclic.order (S i).label (pos i) j).val % (S i).M

/-- For every sufficiently large minimum scale, one assignment works for
the entire finite experiment. The threshold is independent of its size. -/
theorem markers_of_slow_records (p : Constants) (ℓ : ℝ) (hβ : 0 < β)
    (he : e =o[atTop] (fun n : ℕ => remTerm n)) (he0 : ∀ n, 0 ≤ e n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → AtScale p β ℓ e n := by
  obtain ⟨N₁,h₁⟩ := from_counts p hβ
  obtain ⟨N₂,h₂⟩ := error_bound he
  obtain ⟨N₃,h₃⟩ := p.cutoff
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro n hn L H W D _ _ _ _ _ A S B R pos hA hS
  have hn₁ : N₁ ≤ n := by omega
  have hn₂ : N₂ ≤ n := by omega
  have hn₃ : N₃ ≤ n := by omega
  obtain ⟨f,hf,horder⟩ := hS.cyclic (fun m hm => h₃ m (hn₃.trans hm)) pos
  obtain ⟨J,h⟩ := h₁ n hn₁ A S B
    (hA.words fun m hm => h₂ m (hn₂.trans hm)) hS f hf
  refine ⟨J,f,⟨h,fun m hm => stage_gap (h₃ m (hn₃.trans hm)).stages,
    fun i => (h.words i).late _,fun i j => (h.rows i j).late _,
    fun i hi => remaining hi,?_⟩,horder⟩
  intro m hm u t
  exact h.incidence (he0 m) (fun d => hA.fixed m hm d u) (hA.repeated u m hm) t

#print axioms markers_of_slow_records

end Data
end Marker
end LocalDeletion
end

/-!
# Eligibility in a row of full letters

Projection of an enriched row back to the slow alphabet is a bijection.
Every predicate of the initial stage therefore has exactly the same
count before and after attaching cubic data.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data
namespace Lift

open Partition

variable {L H W D E Z : Type} [DecidableEq L] [DecidableEq Z]
  {S : D → Segment L} {i : ℕ} {Q : Fin i → ℕ}
  (G : Lift S Q E Z) {f : ∀ d, ↥(S d).keep → Fin (S d).M}

theorem projection (j : Σ e, Fin (S (G.base e)).M) :
    (G.row f j).image G.proj = ((S (G.base j.1)).line (f (G.base j.1)) j.2).sites := by
  rw [row,image_image]
  exact image_congr fun t _ => G.compatible j.1 t

theorem projection_inj (hf : ∀ i, (S i).Good (f i)) (j : Σ e, Fin (S (G.base e)).M) :
    Set.InjOn G.proj (G.row f j) := by
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hv := (G.compatible j.1 x).symm.trans (he.trans (G.compatible j.1 y))
  have hxy := (hf _).1 x y hv ((mem_row.mp hx).trans (mem_row.mp hy).symm)
  exact congrArg _ hxy

theorem row_card (hf : ∀ i, (S i).Good (f i)) (j : Σ e, Fin (S (G.base e)).M) :
    (G.row f j).card = ((S (G.base j.1)).line (f (G.base j.1)) j.2).sites.card := by
  rw [← G.projection j,card_image_of_injOn (G.projection_inj hf j)]

theorem filter_card (hf : ∀ i, (S i).Good (f i)) (j : Σ e, Fin (S (G.base e)).M)
    (P : L → Prop) [DecidablePred P] :
    ((G.row f j).filter fun z => P (G.proj z)).card =
      (((S (G.base j.1)).line (f (G.base j.1)) j.2).sites.filter P).card := by
  rw [← G.projection j,filter_image]
  exact (card_image_of_injOn (G.projection_inj hf j |>.mono (filter_subset _ _))).symm

theorem late [Fintype W] {A : W → Word L H} {B : ℕ → H → ℝ} {β : ℝ} {J : L → ℕ}
    (h : Assignment A S B β J f) (j : Σ e, Fin (S (G.base e)).M) (t : ℕ) :
    (((G.row f j).filter fun z => t < J (G.proj z)).card:ℝ) ≤ (G.row f j).card * β := by
  rw [G.filter_card h.valid j (fun u => t < J u),G.row_card h.valid j]
  exact (h.rows _ _).late _

#print axioms projection_inj
#print axioms late

end Lift

/-- At stage zero no cubic data are needed. This recovers the
2^(O(m^0.8)) row bound for the slow alphabet itself. -/
theorem Segments.one {L D : Type} [DecidableEq L] [Fintype D] {p : Constants}
    {S : D → Segment L} {N : ℕ} (h : Segments S p N)
    (f : ∀ d, ↥(S d).keep → Fin (S d).M) (u : L) {n : ℕ} (hn : 1 ≤ (n:ℝ)) :
    (((univ.filter fun j => u ∈ (rowLines S f j).sites).filter
      fun j => (rowLines S f j).scale = n).card:ℝ) ≤
        bits ((p.K + 1 / Real.log 2) * segment n) := by
  let Q : Fin 0 → ℕ := fun _ => 1
  let G : Lift S Q D L :=
    { base := id
      codes := fun _ j => Fin.elim0 j
      unique := fun _ _ he => congrArg Prod.fst he
      label := fun d => (S d).label
      proj := id
      compatible := fun _ _ => rfl }
  have h1 := G.one f h u hn (fun _ => Nat.zero_lt_one)
    (C := 0) (by simp)
  simpa only [Lift.rows,Lift.row,Lift.extent,G,id_eq,singleton_subset_iff,
    rowLines,Segment.line,mul_zero,zero_mul,add_zero] using h1

#print axioms Segments.one

end Data
end Marker
end LocalDeletion
end

/-!
# Interface with the predictable-sign law

On a uniform finite space the weighted conditional expectation equals
the arithmetic mean used for deferred signs, and the two definitions
of a valid family of charges are equivalent. This applies in particular
to the product of fair sign variables.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Law

variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω]

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hp : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']

theorem uniform_prob (A : Finset Ω) :
    (uniform Ω).prob A = A.card / (Fintype.card Ω : ℝ) := by
  rw [prob]
  change (∑ _ ∈ A, (Fintype.card Ω : ℝ)⁻¹) = _
  rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem uniform_mean (A : Finset Ω) (f : Ω → ℝ) :
    (uniform Ω).mean A f = PredictableSigns.mean A f := by
  have hp : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mean,uniform_prob]
  change (∑ x ∈ A, (Fintype.card Ω : ℝ)⁻¹ * f x) / _ = _
  rw [← mul_sum,mul_comm,← div_eq_mul_inv,div_div_div_cancel_right₀ hp.ne']
  rfl

theorem uniform_charges [DecidableEq Ω] (bad : ι → Finset Ω) (F : Finset ι) (c : ι → ℝ) :
    (uniform Ω).Charges bad F c ↔ PredictableSigns.Charges bad F c := by
  have hp : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Charges,PredictableSigns.Charges,uniform_prob,← mul_div_assoc,
    div_le_div_iff_of_pos_right hp]

omit [Nonempty Ω] in
private theorem eq_of_weights {μ ν : Law Ω} (h : μ.weight = ν.weight) : μ = ν := by
  cases μ
  cases ν
  congr

theorem tensor_uniform {V : Type} [Fintype V] [DecidableEq V]
    (α : V → Type) [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] :
    tensor (fun v => uniform (α v)) = uniform (∀ v, α v) := by
  apply eq_of_weights
  funext x
  change (∏ v, (Fintype.card (α v) : ℝ)⁻¹) = (Fintype.card (∀ v, α v) : ℝ)⁻¹
  rw [prod_inv_distrib,Fintype.card_pi,Nat.cast_prod]

#print axioms uniform_mean
#print axioms uniform_charges
#print axioms tensor_uniform

end Law
end LocalDeletion
end
