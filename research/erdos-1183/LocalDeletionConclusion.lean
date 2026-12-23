import LocalDeletionSegments

/-!
# Initial markers with the slow-record estimates as input

The assignment is one function from the alphabet of slow letters to the
natural numbers. The cutoff is uniform over the sizes of the alphabet,
scales and sets of word and segment records. Each count of poor records
is taken in the original indexing set and uses every position, including
omitted positions and the anchor.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data

open Scale

variable {L H W D : Type} [DecidableEq L] [Fintype W]
  {A : W → Word L H} {B : ℕ → H → ℝ} {S : D → Segment L}
  {p : Constants} {β : ℝ} {N : ℕ}

def few (J : L → ℕ) (β : ℝ) (r : Line L) : Prop :=
  ((r.sites.filter fun u => 0 < J u).card:ℝ) ≤ r.sites.card * β

def supply (J : L → ℕ) (n : ℕ) (U : Finset L) :=
  U.filter fun u => J u = target n

def poor (J : L → ℕ) (n : ℕ) (U : Finset L) : Prop :=
  ((supply J n U).card:ℝ) < need n

def deficient (J : L → ℕ) (A : W → Word L H) (n : ℕ) (d : H) (u : L) :=
  (bucket A n d u).filter fun i => poor J n (A i).line.sites

/-- Both conclusions of the initial markers lemma. -/
structure Assignment (A : W → Word L H) (S : D → Segment L)
    (B : ℕ → H → ℝ) (β : ℝ) (J : L → ℕ) (f : ∀ i, ↥(S i).keep → Fin (S i).M) : Prop where
  horizon : ∀ u, J u ≤ Words.horizon A
  valid : ∀ i, (S i).Good (f i)
  words : ∀ i, few J β (A i).line
  rows : ∀ i j, few J β ((S i).line (f i) j)
  bound : ∀ n d u, ((deficient J A n d u).card : ℝ) ≤ bits (B n d - (n:ℝ) ^ (997/1000:ℝ))

namespace Words

theorem count_eq (A : W → Word L H) (B : ℕ → H → ℝ) (p : Constants)
    (m : L → Fin (horizon A + 1)) (j : Keys A) :
    (collection A B p j).poor m =
      (deficient (fun u => (m u).val) A j.1.val j.2.1 j.2.2).card := by
  let T := bucket A j.1.val j.2.1 j.2.2
  let J := fun u => (m u).val
  have he : ∀ i : ↥T, (collection A B p j).deficient m ((A i.val).line.sites) ↔
      poor J j.1.val (A i.val).line.sites := by
    intro i
    unfold Raw.deficient poor supply
    have he' : ((A i.val).line.sites.filter fun u => m u = (collection A B p j).stage) =
        ((A i.val).line.sites.filter fun u => J u = target j.1.val) := by
      ext u
      simp only [mem_filter,Fin.ext_iff]
      rfl
    rw [he']
    rfl
  have h : (univ.filter fun i : ↥T => (collection A B p j).deficient m (A i.val).line.sites) =
      (univ.filter fun i : ↥T => poor J j.1.val (A i.val).line.sites) := by
    ext i
    simp only [mem_filter,he]
  unfold Raw.poor
  change (univ.filter fun i : ↥T =>
    (collection A B p j).deficient m (A i.val).line.sites).card = _
  rw [h,← count_filter_eq,count_sites T (fun i => poor J j.1.val (A i).line.sites)]
  rfl

theorem recover (A : W → Word L H) (B : ℕ → H → ℝ) (p : Constants)
    (m : L → Fin (horizon A + 1))
    (hm : ∀ j, ((collection A B p j).poor m : ℝ) ≤ (2:ℝ) ^
      ((collection A B p j).b / Real.log 2 - ((collection A B p j).scale:ℝ) ^ (997/1000:ℝ))) :
    ∀ n d u, ((deficient (fun v => (m v).val) A n d u).card : ℝ) ≤
      bits (B n d - (n:ℝ) ^ (997/1000:ℝ)) := by
  intro n d u
  by_cases hn : n ∈ scales A
  · let j : Keys A := (⟨n,hn⟩,d,u)
    have he := hm j
    rw [count_eq] at he
    change ((deficient (fun v => (m v).val) A n d u).card : ℝ) ≤
      (2:ℝ) ^ (Real.log 2 * B n d / Real.log 2 - (n:ℝ) ^ (997/1000:ℝ)) at he
    rwa [mul_div_cancel_left₀ _ log_two.ne'] at he
  · have he : bucket A n d u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun i hi => hn (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2.1⟩)
    rw [deficient,he,filter_empty,card_empty,Nat.cast_zero]
    exact (bits_pos _).le

end Words

/-- The marker conclusions are simultaneous and uniform. The ambient
constants and the upper fraction are chosen before the experiment.
Any fixed valid row assignment can be used. -/
def Result (p : Constants) (β : ℝ) (N : ℕ) : Prop :=
  ∀ {L H W D : Type} [DecidableEq L] [Fintype L] [Fintype H] [Fintype W] [Fintype D]
    (A : W → Word L H) (S : D → Segment L) (B : ℕ → H → ℝ),
    Words A B p N → Segments S p N →
      ∀ f : ∀ i, ↥(S i).keep → Fin (S i).M,
        (∀ i, (S i).Good (f i)) → ∃ J : L → ℕ, Assignment A S B β J f

theorem from_counts (p : Constants) (hβ : 0 < β) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Result p β n := by
  obtain ⟨n₁,h₁⟩ := markers hβ p.pos p.cost_pos
  obtain ⟨n₂,h₂⟩ := p.cutoff
  refine ⟨max n₁ n₂,?_⟩
  intro n hn L H W D _ _ _ _ _ A S B hA hS f hf
  have hn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : n₂ ≤ n := (le_max_right _ _).trans hn
  have ht (x : ℕ) (hx : n ≤ x) := h₂ x (hn₂.trans hx)
  have hW := hA.lines ht
  have hR := hS.allocated ht f hf
  let X := Words.collection A B p
  have hc (j) : (X j).Input n₁ p.a :=
    { hA.input ht j with large := hn₁.trans (hA.large_scale j.1) }
  obtain ⟨m,hu,hv,hw⟩ := h₁ (fun i => (A i).line) (rowLines S f) X
    { hW with large := fun i => hn₁.trans (hW.large i) }
    { hR with large := fun i => hn₁.trans (hR.large i) }
    hc (hA.hits ht)
  exact ⟨fun u => (m u).val,fun u => Nat.le_of_lt_succ (m u).isLt,hf,
    fun i => hu i,fun i j => hv ⟨i,j⟩,Words.recover A B p m hw⟩

#print axioms from_counts

end Data
end Marker
end LocalDeletion
end

/-!
# Incidence after fixing the markers

Above any stage the number of late starts cannot exceed the number
above stage zero. Removing the omitted sites costs at most one supplied
site per omission. In each of the three classes, the old error function
in the logarithmic count survives unchanged. The low-projection repeat
count is the separate repeated-pair input from Section 13.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data

open Scale

variable {L H W D : Type} [DecidableEq L] [Fintype W]
  {A : W → Word L H} {B : ℕ → H → ℝ} {S : D → Segment L}
  {β : ℝ} {J : L → ℕ} {f : ∀ i, ↥(S i).keep → Fin (S i).M}

/-- The upper horizon is supplied by the cubic product estimates. -/
theorem target_lt {n i : ℕ} (hn : 1 ≤ (n:ℝ))
    (hi : (n:ℝ) ^ (994/1000:ℝ) < (2:ℝ) ^ i) : target n < i := by
  have hl := Real.log_lt_log (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _) hi
  rw [Real.log_rpow (zero_lt_one.trans_le hn),Real.log_pow] at hl
  apply (Nat.cast_lt (α := ℝ)).mp
  refine (target_le hn).trans_lt ?_
  rw [Real.logb,← mul_div_assoc]
  exact (div_lt_iff₀ log_two).mpr hl

omit [DecidableEq L] in
theorem few.late {r : Line L} (h : few J β r) (i : ℕ) :
    ((r.sites.filter fun u => i < J u).card:ℝ) ≤ r.sites.card * β := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro u hu
  exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(Nat.zero_le i).trans_lt (mem_filter.mp hu).2⟩

/-- The inequality is for nonomitted sites in the original record. -/
theorem remaining {n : ℕ} {U O : Finset L} (h : ¬ poor J n U) :
    need n - O.card ≤ (supply J n (U \ O)).card := by
  have hn : need n ≤ (supply J n U).card := le_of_not_gt h
  have hs : supply J n U ⊆ supply J n (U \ O) ∪ O := by
    intro u hu
    by_cases ho : u ∈ O
    · exact mem_union_right _ ho
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨(mem_filter.mp hu).1,ho⟩,(mem_filter.mp hu).2⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  apply sub_le_iff_le_add.mpr
  exact hn.trans (by exact_mod_cast hc)

/-- Supply guaranteed after any set of at most K m^(1/4) omissions. -/
theorem supply_lower {n : ℕ} {U O : Finset L} (h : ¬ poor J n U)
    {K : ℝ} (hO : (O.card:ℝ) ≤ K * (n:ℝ) ^ (1/4:ℝ)) :
    (n:ℝ) ^ (998/1000:ℝ) - K * (n:ℝ) ^ (1/4:ℝ) ≤ (supply J n (U \ O)).card :=
  le_trans (sub_le_sub_left hO _) (remaining h)

inductive Tier (H : Type) where
  | poor : H → Tier H
  | supplied : H → Tier H
  | repeated : Tier H

/-- The last tier is the repeat case with all the coarser
projections distinct. Its base exponent is given separately. -/
def selected (J : L → ℕ) (A : W → Word L H) (R : W → Prop) (n : ℕ) (u : L) :
    Tier H → Finset W
  | .poor d => deficient J A n d u
  | .supplied d => (bucket A n d u).filter fun i => ¬ poor J n (A i).line.sites
  | .repeated => (singles A u n).filter R

def exponent (B : ℕ → H → ℝ) (E : ℕ → ℝ) (n : ℕ) : Tier H → ℝ
  | .poor d => B n d - (n:ℝ) ^ (997/1000:ℝ)
  | .supplied d => B n d
  | .repeated => E n

/-- The new one-letter incidence bound, for any nonnegative input error
e and any bound E on the base exponent for repeated projections. -/
theorem Assignment.incidence (h : Assignment A S B β J f) {R : W → Prop}
    {n : ℕ} {u : L} {e : ℝ} {E : ℕ → ℝ} (he : 0 ≤ e)
    (hf : ∀ d, ((bucket A n d u).card:ℝ) ≤ bits (B n d + e))
    (hr : (((singles A u n).filter R).card:ℝ) ≤ bits (E n + e)) (t : Tier H) :
    ((selected J A R n u t).card:ℝ) ≤ bits (exponent B E n t + e) := by
  cases t with
  | poor d => exact (h.bound n d u).trans (bits_mono (le_add_of_nonneg_right he))
  | supplied d =>
      exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (hf d)
  | repeated => exact hr

#print axioms target_lt
#print axioms supply_lower
#print axioms Assignment.incidence

end Data
end Marker
end LocalDeletion
end

/-!
# Light rows after the cubic labels are added

Through one full letter, a row is specified by a slow segment record,
a pair of start and step residues modulo the cube of each prime and a
row number. For four full letters the stronger record bound is an input.
These results use the ordinary slow-record and four-letter estimates
from Section 13 and the bound on the sum of the prime logarithms.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
namespace Data

open Scale Partition

variable {L D E Z : Type} [DecidableEq L] [DecidableEq Z]
  {S : D → Segment L} {i : ℕ} {Q : Fin i → ℕ}

/-- A choice of start and step residue at each cubic index. -/
abbrev Paths (Q : Fin i → ℕ) :=
  ∀ j, Fin ((Q j)^3) × Fin ((Q j)^3)

theorem path_count (h : ∀ j, 0 < Q j) :
    (Fintype.card (Paths Q) : ℝ) = bits (6 * ∑ j, Real.logb 2 (Q j)) := by
  change (Fintype.card (∀ j, Fin ((Q j)^3) × Fin ((Q j)^3)) : ℝ) = _
  rw [Fintype.card_pi,Nat.cast_prod,mul_sum,bits,
    Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
  refine prod_congr rfl (fun j _ => ?_)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    show 6 * Real.logb 2 (Q j) = Real.logb 2 (Q j) * (↑(6:ℕ):ℝ) by norm_num; ring,
    Real.rpow_mul_natCast (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast h j : (0:ℝ) < Q j)]
  ring

theorem mult_bits {x t K : ℝ} (hx : 1 ≤ x) (ht : 4/100 ≤ t) :
    mult x * bits (K * x ^ t) ≤ bits ((K + 1 / Real.log 2) * x ^ t) := by
  have hm : mult x ≤ x ^ t := Real.rpow_le_rpow_of_exponent_le hx ht
  have he : mult x ≤ Real.exp (x ^ t) := by linarith [Real.add_one_le_exp (x ^ t)]
  rw [bits_eq,bits_eq]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← mul_assoc (Real.log 2) (K + 1 / Real.log 2) (x ^ t),mul_add (Real.log 2),
    mul_div_cancel₀ _ log_two.ne']
  ring_nf

theorem bits_add (x y : ℝ) : bits (x + y) = bits x * bits y :=
  Real.rpow_add (by norm_num) _ _

/-- A stage record refines an underlying slow record. Once all residues
are given, the full label sequence and the divisor classes are determined.
The injectivity assumption expresses this reconstruction fact. -/
structure Lift (S : D → Segment L) (Q : Fin i → ℕ) (E Z : Type) where
  base : E → D
  codes : E → Paths Q
  unique : Function.Injective (fun e => (base e,codes e))
  label : ∀ e, ↥(S (base e)).keep → Z
  proj : Z → L
  compatible : ∀ e j, proj (label e j) = (S (base e)).label j

namespace Lift

variable (G : Lift S Q E Z) (f : ∀ d, ↥(S d).keep → Fin (S d).M)

def row (j : Σ e, Fin (S (G.base e)).M) : Finset Z :=
  (Partition.row (f (G.base j.1)) j.2).image (G.label j.1)

variable [Fintype E]

def extent (e : E) := (S (G.base e)).scale

def records (T : Finset Z) (n : ℕ) :=
  (univ.filter fun e => ∀ z ∈ T, ∃ j, G.label e j = z).filter fun e => G.extent e = n

def rows (T : Finset Z) (n : ℕ) :=
  (univ.filter fun j => T ⊆ G.row f j).filter fun j => G.extent j.1 = n

theorem row_count (T : Finset Z) (n : ℕ) :
    ((G.rows f T n).card:ℝ) ≤ mult n * (G.records T n).card := by
  let F (e : E) := (univ : Finset (Fin (S (G.base e)).M))
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (expand_count (G.records T n) F
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) le_rfl ?_)
  · rintro ⟨e,j⟩ hj
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hj
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h₁⟩,mem_univ _⟩
    intro z hz
    obtain ⟨t,_,he⟩ := mem_image.mp ((mem_filter.mp h₀).2 hz)
    exact ⟨t,he⟩
  · intro e he
    have hn : (S (G.base e)).scale = n := (mem_filter.mp he).2
    rw [← hn]
    simpa only [F,card_univ,Fintype.card_fin] using (S (G.base e)).small

theorem four {n : ℕ} {T : Finset Z} (hn : 1 ≤ (n:ℝ)) (hT : T.card = 4)
    {K : ℝ} (h : ∀ R : Finset Z, R.card = 4 →
      ((G.records R n).card:ℝ) ≤ bits (K * (n:ℝ) ^ (30/100:ℝ))) :
    ((G.rows f T n).card:ℝ) ≤ bits ((K + 1 / Real.log 2) * (n:ℝ) ^ (30/100:ℝ)) :=
  (G.row_count f T n).trans ((mul_le_mul_of_nonneg_left (h T hT)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (mult_bits hn (by norm_num)))

variable [Fintype D] {N : ℕ} {p : Constants}

theorem record_count (h : Segments S p N) (z : Z) (n : ℕ) :
    ((G.records {z} n).card:ℝ) ≤ bits (p.K * segment n) * Fintype.card (Paths Q) := by
  let A := (univ.filter fun d => ∃ j, (S d).letter j = G.proj z).filter
    fun d => (S d).scale = n
  let T := (univ : Finset (Paths Q))
  have hs : Set.MapsTo (fun e => (G.base e,G.codes e)) (G.records {z} n)
      (A ×ˢ T : Finset (D × Paths Q)) := by
    intro e he
    obtain ⟨h₀,h₁⟩ := mem_filter.mp he
    obtain ⟨j,hj⟩ := (mem_filter.mp h₀).2 z (mem_singleton_self z)
    have hm := (G.compatible e j).symm.trans (congrArg G.proj hj)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,⟨j.val,hm⟩⟩,h₁⟩,mem_univ _⟩
  refine (Nat.cast_le.mpr (card_le_card_of_injOn _ hs G.unique.injOn)).trans ?_
  rw [card_product,Nat.cast_mul,show T.card = _ from card_univ]
  exact mul_le_mul_of_nonneg_right (h.through _ _) (Nat.cast_nonneg _)

/-- The row bound through one prescribed Kᵢ. -/
theorem one (h : Segments S p N) (z : Z) {n : ℕ} (hn : 1 ≤ (n:ℝ))
    (hq : ∀ j, 0 < Q j) {C : ℝ} (hs : ∑ j, Real.logb 2 (Q j) ≤ C * (2:ℝ)^i) :
    ((G.rows f {z} n).card:ℝ) ≤ bits ((p.K + 1 / Real.log 2) * segment n +
      6 * C * (2:ℝ)^i) := by
  have ht := (G.row_count f {z} n).trans (mul_le_mul_of_nonneg_left
    (G.record_count h z n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [← mul_assoc,path_count hq] at ht
  refine ht.trans ?_
  rw [bits_add]
  exact mul_le_mul (mult_bits hn (by norm_num)) (bits_mono (by linarith))
    (bits_pos _).le (bits_pos _).le

#print axioms four
#print axioms one

end Lift
end Data
end Marker
end LocalDeletion
end
