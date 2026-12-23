import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predictable deferred signs on a finite cube

A raw configuration assigns a fair sign to each site. The output is that
sign or zero according to a decision made from strictly earlier raw signs.
We use uniform finite averages and identify conditioning with restriction
to a nonempty set of assignments.

The product has mean one when all remaining constraints avoid the tested
sites. The proof also allows one test per block under whole-block reversal,
or both kinds of tests together. For the latter we require the reversal to
preserve the decision at its own test site. The reinsertion estimate assumes
bounds on conditional failure probabilities and the total charge per site.
These are the product estimates in Section 3 of the deferred-sign law.
The budget recursion, its equivariance and the estimates on scale sums
are separate inputs.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PredictableSigns

variable {V Ω ι : Type}

/-- Uniform mean on the allowed configurations. Theorems asserting exact
mean one require a nonempty conditioning event. -/
def mean (A : Finset Ω) (f : Ω → ℝ) : ℝ := (∑ x ∈ A, f x) / A.card

private theorem card_pos_real {A : Finset Ω} (h : A.Nonempty) :
    0 < (A.card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr h)

/-- An odd function sums to zero on an invariant finite set. -/
private theorem sum_odd (A : Finset Ω) (f : Ω → ℝ) (r : Ω → Ω)
    (hinv : Function.Involutive r) (hA : ∀ x ∈ A, r x ∈ A)
    (hodd : ∀ x ∈ A, f (r x) = - f x) :
    ∑ x ∈ A, f x = 0 := by
  have he : (∑ x ∈ A, f x) = ∑ x ∈ A, - f x := by
    refine sum_nbij' r r hA hA (fun x _ => hinv x) (fun x _ => hinv x) ?_
    intro x hx
    rw [hodd x hx, neg_neg]
  rw [sum_neg_distrib] at he
  linarith

/-- Integrate the largest remaining test by a reflection that preserves
each earlier factor and negates the increment at that test. -/
theorem reflected_product [LinearOrder V] (A : Finset Ω) (T : Finset V)
    (y : V → Ω → ℝ) (r : V → Ω → Ω)
    (hinv : ∀ v ∈ T, Function.Involutive (r v))
    (hA : ∀ v ∈ T, ∀ x ∈ A, r v x ∈ A)
    (hodd : ∀ v ∈ T, ∀ x ∈ A, y v (r v x) = - y v x)
    (hpast : ∀ v ∈ T, ∀ u ∈ T, u < v → ∀ x ∈ A, y u (r v x) = y u x) :
    (∑ x ∈ A, ∏ v ∈ T, (1 + y v x)) = (A.card : ℝ) := by
  induction T using Finset.induction_on_max with
  | h0 => simp
  | step v S hlt ih =>
    have hv : v ∈ insert v S := mem_insert_self _ _
    have hs : S ⊆ insert v S := subset_insert _ _
    have hn : v ∉ S := fun h => lt_irrefl _ (hlt v h)
    have hz : (∑ x ∈ A, y v x * ∏ u ∈ S, (1 + y u x)) = 0 := by
      apply sum_odd _ _ (r v) (hinv v hv) (hA v hv)
      intro x hx
      have he : (∏ u ∈ S, (1 + y u (r v x))) = ∏ u ∈ S, (1 + y u x) := by
        apply prod_congr rfl
        intro u hu
        rw [hpast v hv u (hs hu) (hlt u hu) x hx]
      rw [he, hodd v hv x hx, neg_mul]
    simp_rw [prod_insert hn, add_mul, one_mul]
    rw [sum_add_distrib, hz, add_zero]
    exact ih (fun u hu => hinv u (hs hu)) (fun u hu => hA u (hs hu))
      (fun u hu => hodd u (hs hu)) (fun u hu w hw => hpast u (hs hu) w (hs hw))

abbrev Config (V : Type) := V → Bool
abbrev Decision (V : Type) := V → Config V → Bool

/-- The sign at a site before deferrals. -/
def raw (v : V) (x : Config V) : ℝ := if x v then 1 else -1

/-- A false decision postpones the site. -/
def Z (g : Decision V) (v : V) (x : Config V) : ℝ :=
  if g v x then raw v x else 0

/-- The output is either the original binary sign or a deferral. -/
theorem sign_or_zero (g : Decision V) (v : V) (x : Config V) :
    (raw v x = -1 ∨ raw v x = 1) ∧ (Z g v x = raw v x ∨ Z g v x = 0) := by
  cases h : g v x <;> cases k : x v <;> simp [Z, raw, h, k]


/-- Test statistic with arbitrary real coefficients. -/
def gain (g : Decision V) (a : V → ℝ) (T : Finset V) (x : Config V) : ℝ :=
  ∏ v ∈ T, (1 + a v * Z g v x)

theorem gain_nonneg {a : V → ℝ} {T : Finset V}
    (ha : ∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) (g : Decision V) (x : Config V) :
    0 ≤ gain g a T x := by
  apply prod_nonneg
  intro v hv
  obtain ⟨hl, hu⟩ := ha v hv
  unfold Z raw
  split_ifs <;> linarith

/-- Simultaneous negation on a specified set of coordinates. -/
def flip (p : V → Prop) (x : Config V) : Config V :=
  fun u => if p u then !(x u) else x u

theorem flip_involutive (p : V → Prop) : Function.Involutive (flip p) := by
  intro x
  funext u
  by_cases h : p u <;> simp [flip, h]

private theorem raw_flip {v : V} {p : V → Prop} (hv : p v) (x : Config V) :
    raw v (flip p x) = - raw v x := by
  cases h : x v <;> simp [raw, flip, hv, h]

section Ordered

variable [LinearOrder V] {g : Decision V} {T : Finset V} {A : Finset (Config V)}

/-- No decision sees the current or later raw signs. -/
def Predictable (g : Decision V) : Prop :=
  ∀ v x y, (∀ w, w < v → x w = y w) → g v x = g v y

/-- A decision and its sign agree on histories through the site. -/
theorem Predictable.agree (hg : Predictable g) (u : V) (x y : Config V)
    (h : ∀ w, w ≤ u → x w = y w) : Z g u x = Z g u y := by
  unfold Z raw
  rw [hg u x y (fun w hw => h w hw.le), h u le_rfl]

/-- For each requested factor choose a flip which fixes the conditioning
event and the decision, and misses all histories through earlier tests. -/
theorem mean_by_flips (hg : Predictable g) (hA : A.Nonempty) (a : V → ℝ)
    (p : V → V → Prop)
    (hself : ∀ v ∈ T, p v v)
    (hpast : ∀ v ∈ T, ∀ u ∈ T, u < v → ∀ w, w ≤ u → ¬ p v w)
    (hclosed : ∀ v ∈ T, ∀ x ∈ A, flip (p v) x ∈ A)
    (hkeep : ∀ v ∈ T, ∀ x ∈ A, g v (flip (p v) x) = g v x) :
    mean A (gain g a T) = 1 := by
  apply (div_eq_iff (card_pos_real hA).ne').mpr
  rw [one_mul]
  refine reflected_product A T (fun v x => a v * Z g v x)
    (fun v => flip (p v)) (fun v _ => flip_involutive _) hclosed ?_ ?_
  · intro v hv x hx
    dsimp only [Z]
    rw [hkeep v hv x hx, raw_flip (hself v hv)]
    split <;> simp
  · intro v hv u hu huv x _
    dsimp only
    rw [hg.agree u (flip (p v) x) x (by
      intro w hw
      exact if_neg (hpast v hv u hu huv w hw))]

/-- A free set of sites can be reassigned arbitrarily while all other
raw signs remain pinned. -/
def FreeOn (A : Finset (Config V)) (T : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y : Config V, (∀ u, u ∉ T → y u = x u) → y ∈ A

/-- Includes arbitrary pins outside T and arbitrary constraints on the
other coordinates. The identity needs no coefficient bound. -/
theorem mean_free (hg : Predictable g) (hA : A.Nonempty) (hfree : FreeOn A T)
    (a : V → ℝ) : mean A (gain g a T) = 1 := by
  apply mean_by_flips hg hA a (fun v w => w = v) (fun _ _ => rfl)
  · intro v _ u _ huv w hw
    exact (lt_of_le_of_lt hw huv).ne
  · intro v hv x hx
    apply hfree x hx
    intro u hu
    exact if_neg (show u ≠ v from fun he => hu (he.symm ▸ hv))
  · intro v _ x _
    apply hg
    intro w hw
    exact if_neg hw.ne

/-- The no-deferral case gives the raw product identity. -/
theorem mean_raw (hA : A.Nonempty) (hfree : FreeOn A T) (a : V → ℝ) :
    mean A (fun x => ∏ v ∈ T, (1 + a v * raw v x)) = 1 := by
  have hp : Predictable (V := V) (fun _ _ => true) := fun _ _ _ _ => rfl
  simpa only [gain, Z, if_true] using mean_free hp hA hfree a

/-- Each of the sites in U is the only tested site in its block. T may
contain several sites of any other block. -/
def Isolated {β : Type} (q : V → β) (T U : Finset V) : Prop :=
  ∀ v ∈ U, ∀ u ∈ T ∪ U, q u = q v → u = v

/-- Reversing a whole block preserves the online choice at its test site. -/
def EvenDecision {β : Type} (q : V → β) (g : Decision V) (U : Finset V) : Prop :=
  ∀ v ∈ U, ∀ x, g v (flip (fun w => q w = q v) x) = g v x

/-- Raw flips at T and block reversals at U may be combined in a single
product. The block labels are nondecreasing in the processing order. -/
theorem mean_mixed {β : Type} [LinearOrder β] {q : V → β} {U : Finset V}
    (hg : Predictable g) (hA : A.Nonempty) (hfree : FreeOn A T)
    (hq : Monotone q) (hsep : Isolated q T U) (heven : EvenDecision q g U)
    (hrev : ∀ v ∈ U, ∀ x ∈ A, flip (fun w => q w = q v) x ∈ A)
    (a : V → ℝ) : mean A (gain g a (T ∪ U)) = 1 := by
  let p : V → V → Prop := fun v => if v ∈ U then fun w => q w = q v else fun w => w = v
  apply mean_by_flips hg hA a p
  · intro v _
    by_cases hv : v ∈ U <;> simp [p, hv]
  · intro v _ u hu huv w hw
    by_cases hv : v ∈ U
    · have hlt : q u < q v := lt_of_le_of_ne (hq huv.le)
        (fun he => huv.ne (hsep v hv u hu he))
      simpa only [p, if_pos hv] using (lt_of_le_of_lt (hq hw) hlt).ne
    · simpa only [p, if_neg hv] using (lt_of_le_of_lt hw huv).ne
  · intro v hv x hx
    by_cases h : v ∈ U
    · simpa only [p, if_pos h] using hrev v h x hx
    · have hvT := (mem_union.mp hv).resolve_right h
      apply hfree x hx
      intro u hu
      have hne : u ≠ v := fun e => hu (e.symm ▸ hvT)
      simp [flip, p, h, hne]
  · intro v _ x _
    by_cases h : v ∈ U
    · simpa only [p, if_pos h] using heven v h x
    · apply hg
      intro u hu
      simp [flip, p, h, hu.ne]

/-- Whole-block symmetry alone gives an exact mean on a separated set. -/
theorem mean_separated {β : Type} [LinearOrder β] {q : V → β}
    (hg : Predictable g) (hA : A.Nonempty) (hq : Monotone q)
    (hsep : Set.InjOn q T) (heven : EvenDecision q g T)
    (hrev : ∀ v ∈ T, ∀ x ∈ A, flip (fun w => q w = q v) x ∈ A)
    (a : V → ℝ) : mean A (gain g a T) = 1 := by
  have hfree : FreeOn A ∅ := by
    intro x hx y h
    rwa [show y = x from funext fun u => h u (notMem_empty _)]
  have hi : Isolated q ∅ T := by
    intro v hv u hu he
    rw [empty_union] at hu
    exact hsep hu hv he
  simpa only [empty_union] using mean_mixed hg hA hfree hq hi heven hrev a


end Ordered

/-- Counting form of Markov's inequality for any finite witness event. -/
theorem witness_bound {A W : Finset Ω} {f : Ω → ℝ} {r C : ℝ}
    (hA : A.Nonempty) (hf : ∀ x ∈ A, 0 ≤ f x) (hm : mean A f ≤ C)
    (hW : W ⊆ A) (hr : ∀ x ∈ W, r ≤ f x) :
    (W.card : ℝ) * r ≤ C * A.card := by
  calc
    _ = ∑ _x ∈ W, r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ W, f x := sum_le_sum hr
    _ ≤ ∑ x ∈ A, f x := sum_le_sum_of_subset_of_nonneg hW (fun x hx _ => hf x hx)
    _ ≤ _ := (div_le_iff₀ (card_pos_real hA)).mp hm

/-- A raw witness above threshold r on the full fair cube has mass at
most 1/r for r positive. The statement is in cross-multiplied form. -/
theorem raw_witness_bound [Fintype V] [LinearOrder V] {a : V → ℝ} {T : Finset V}
    (ha : ∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) (W : Finset (Config V)) {r : ℝ}
    (hW : ∀ x ∈ W, r ≤ ∏ v ∈ T, (1 + a v * raw v x)) :
    (W.card : ℝ) * r ≤ Fintype.card (Config V) := by
  have hA : (univ : Finset (Config V)).Nonempty := ⟨fun _ => true, mem_univ _⟩
  have hfree : FreeOn (univ : Finset (Config V)) T := fun _ _ y _ => mem_univ y
  have hf : ∀ x ∈ (univ : Finset (Config V)), 0 ≤ ∏ v ∈ T, (1 + a v * raw v x) := by
    intro x _
    simpa only [gain, Z, if_true] using gain_nonneg ha (fun _ _ => true) x
  simpa only [one_mul, card_univ] using
    witness_bound hA hf (mean_raw hA hfree a).le (subset_univ W) hW


section Conditioning

variable [Fintype Ω] {bad : ι → Finset Ω} {c : ι → ℝ} {F R : Finset ι}

/-- Configurations avoiding a subfamily of forbidden events. -/
def avoid (bad : ι → Finset Ω) (F : Finset ι) : Finset Ω :=
  univ.filter fun x => ∀ i ∈ F, x ∉ bad i

@[simp] theorem mem_avoid {x : Ω} :
    x ∈ avoid bad F ↔ ∀ i ∈ F, x ∉ bad i := by simp [avoid]

@[simp] theorem avoid_empty (bad : ι → Finset Ω) : avoid bad ∅ = univ := by
  ext
  simp

theorem avoid_anti (h : R ⊆ F) : avoid bad F ⊆ avoid bad R := by
  intro x hx
  exact mem_avoid.mpr fun i hi => mem_avoid.mp hx i (h hi)

variable [DecidableEq Ω] [DecidableEq ι]

theorem avoid_insert (i : ι) (R : Finset ι) :
    avoid bad (insert i R) = avoid bad R \ bad i := by
  ext x
  simp [and_comm]

/-- Upper bound on each conditional failure probability, written without
division to avoid any presumption of positivity. -/
def Charges (bad : ι → Finset Ω) (F : Finset ι) (c : ι → ℝ) : Prop :=
  ∀ R ⊆ F, ∀ i ∈ F, i ∉ R →
    ((avoid bad R ∩ bad i).card : ℝ) ≤ c i * (avoid bad R).card

omit [DecidableEq ι] in
theorem Charges.restrict (h : Charges bad F c) (hR : R ⊆ F) : Charges bad R c :=
  fun D hD i hi => h D (hD.trans hR) i (hR hi)

/-- Reinserting D omitted events costs at most the reciprocal of the
product of their survival factors. -/
theorem Charges.survive (h : Charges bad F c) (hR : R ⊆ F)
    (hc : ∀ i ∈ F, c i ≤ 1) :
    (∏ i ∈ F \ R, (1 - c i)) * (avoid bad R).card ≤ (avoid bad F).card := by
  suffices hs : ∀ D ⊆ F \ R,
      (∏ i ∈ D, (1 - c i)) * (avoid bad R).card ≤ (avoid bad (D ∪ R)).card by
    simpa only [sdiff_union_of_subset hR] using hs (F \ R) Subset.rfl
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    intro hD
    obtain ⟨hiF, hiR⟩ := mem_sdiff.mp (hD (mem_insert_self i D))
    have hd : D ⊆ F \ R := (subset_insert i D).trans hD
    have sub : D ∪ R ⊆ F := union_subset (hd.trans sdiff_subset) hR
    have hn : i ∉ D ∪ R := fun hm => hiR ((mem_union.mp hm).resolve_left hi)
    have hh := h (D ∪ R) sub i hiF hn
    have he : ((avoid bad (D ∪ R) \ bad i).card : ℝ) +
          (avoid bad (D ∪ R) ∩ bad i).card = (avoid bad (D ∪ R)).card := by
      rw [← Nat.cast_add, card_sdiff_add_card_inter]
    rw [prod_insert hi, mul_assoc, insert_union, avoid_insert]
    refine (mul_le_mul_of_nonneg_left (ih hd) (sub_nonneg.mpr (hc i hiF))).trans ?_
    linarith

/-- The charge bounds with charges below one ensure positive mass. -/
theorem Charges.nonempty [Nonempty Ω] (h : Charges bad F c)
    (hc : ∀ i ∈ F, c i < 1) : (avoid bad F).Nonempty := by
  have hsur := h.survive (empty_subset F) (fun i hi => (hc i hi).le)
  rw [sdiff_empty, avoid_empty] at hsur
  have hp : 0 < ∏ i ∈ F, (1 - c i) :=
    prod_pos fun i hi => sub_pos.mpr (hc i hi)
  have hu : 0 < ((univ : Finset Ω).card : ℝ) := card_pos_real univ_nonempty
  exact card_pos.mp (Nat.cast_pos.mp ((mul_pos hp hu).trans_le hsur))

omit [DecidableEq ι] in
/-- Exponential lower bound on a product of survival factors. -/
theorem exp_survival {D : Finset ι} (hc : ∀ i ∈ D, 0 ≤ c i ∧ c i ≤ 1 / 2) :
    Real.exp (-(2 * ∑ i ∈ D, c i)) ≤ ∏ i ∈ D, (1 - c i) := by
  rw [← neg_mul, mul_sum, Real.exp_sum]
  apply prod_le_prod (fun i _ => (Real.exp_pos _).le)
  intro i hi
  obtain ⟨hl, hu⟩ := hc i hi
  rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hn : 0 ≤ 1 - c i := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * c i)) hn)
  nlinarith [mul_nonneg hl (show 0 ≤ 1 - 2 * c i by linarith)]

omit [Fintype Ω] [DecidableEq Ω] in
/-- A cardinality comparison suffices for any nonnegative test. -/
theorem mean_le_of_card {A B : Finset Ω} (hA : A.Nonempty) (hAB : A ⊆ B)
    {K : ℝ} (hcard : (B.card : ℝ) ≤ K * A.card)
    {f : Ω → ℝ} (hf : ∀ x ∈ B, 0 ≤ f x) :
    mean A f ≤ K * mean B f := by
  have hB := card_pos_real (hA.mono hAB)
  have hm : 0 ≤ mean B f := div_nonneg (sum_nonneg hf) hB.le
  apply (div_le_iff₀ (card_pos_real hA)).mpr
  calc
    _ ≤ ∑ x ∈ B, f x := sum_le_sum_of_subset_of_nonneg hAB (fun x hx _ => hf x hx)
    _ = mean B f * B.card := (div_mul_cancel₀ _ hB.ne').symm
    _ ≤ mean B f * (K * A.card) := mul_le_mul_of_nonneg_left hcard hm
    _ = _ := by ring

/-- Deleting the constraints outside R and then restoring them, with
the exact charge product for arbitrary charges below one. -/
theorem Charges.reinsert [Nonempty Ω] (h : Charges bad F c) (hR : R ⊆ F)
    (hc : ∀ i ∈ F, c i < 1) {f : Ω → ℝ} (hf : ∀ x ∈ avoid bad R, 0 ≤ f x) :
    mean (avoid bad F) f ≤ (∏ i ∈ F \ R, (1 - c i))⁻¹ * mean (avoid bad R) f := by
  have hp : 0 < ∏ i ∈ F \ R, (1 - c i) :=
    prod_pos fun i hi => sub_pos.mpr (hc i (mem_sdiff.mp hi).1)
  apply mean_le_of_card (h.nonempty hc) (avoid_anti hR) _ hf
  exact (le_inv_mul_iff₀ hp).mpr (h.survive hR fun i hi => (hc i hi).le)

/-- The exponential form of the finite deletion bound. -/
theorem Charges.reinsert_exp [Nonempty Ω] (h : Charges bad F c) (hR : R ⊆ F)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2)
    {f : Ω → ℝ} (hf : ∀ x ∈ avoid bad R, 0 ≤ f x) :
    mean (avoid bad F) f ≤ Real.exp (2 * ∑ i ∈ F \ R, c i) * mean (avoid bad R) f := by
  have hc' : ∀ i ∈ F, c i < 1 := fun i hi => by linarith [(hc i hi).2]
  have he := exp_survival (D := F \ R) (fun i hi => hc i (mem_sdiff.mp hi).1)
  rw [Real.exp_neg] at he
  have hcard : (avoid bad R).card ≤
      Real.exp (2 * ∑ i ∈ F \ R, c i) * (avoid bad F).card := by
    apply (inv_mul_le_iff₀ (Real.exp_pos _)).mp
    refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
    exact h.survive hR fun i hi => (hc' i hi).le
  exact mean_le_of_card (h.nonempty hc') (avoid_anti hR) hcard hf

end Conditioning


section Supports

variable {F : Finset ι} {bad : ι → Finset (Config V)} {S : ι → Finset V}
  {T : Finset V} {c : ι → ℝ} {τ : ℝ}

/-- The i-th event depends only on the sites of its given support. -/
def Localized {α : V → Type} (bad : ι → Finset (∀ v, α v)) (F : Finset ι)
    (S : ι → Finset V) : Prop :=
  ∀ i ∈ F, ∀ x y : (∀ v, α v), (∀ v ∈ S i, x v = y v) → x ∈ bad i → y ∈ bad i

/-- The remaining constraints after deleting those which touch T. -/
def away [DecidableEq V] (F : Finset ι) (S : ι → Finset V) (T : Finset V) : Finset ι :=
  F.filter fun i => Disjoint (S i) T

theorem away_subset [DecidableEq V] : away F S T ⊆ F := filter_subset _ _

/-- Sum of weights of the omitted constraints, charging each to all
tested sites on its support. -/
theorem omitted_le [DecidableEq V] [DecidableEq ι]
    (hc : ∀ i ∈ F, 0 ≤ c i)
    (hτ : ∀ v ∈ T, (∑ i ∈ F with v ∈ S i, c i) ≤ τ) :
    (∑ i ∈ F \ away F S T, c i) ≤ τ * T.card := by
  let D := F \ away F S T
  have sub : D ⊆ F := sdiff_subset
  calc
    _ ≤ ∑ i ∈ D, ∑ v ∈ T, if v ∈ S i then c i else 0 := by
      apply sum_le_sum
      intro i hi
      have hn : ¬Disjoint (S i) T := fun hd =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi, hd⟩)
      obtain ⟨v, hv, hvT⟩ := Finset.not_disjoint_iff.mp hn
      have hn' : ∀ w ∈ T, 0 ≤ if w ∈ S i then c i else 0 := by
        intro w _
        split
        · exact hc i (sub hi)
        · exact le_rfl
      simpa only [if_pos hv] using single_le_sum hn' hvT
    _ ≤ ∑ _v ∈ T, τ := by
      rw [sum_comm]
      refine sum_le_sum fun v hv => le_trans ?_ (hτ v hv)
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => hc i (mem_filter.mp hi).1)
      intro i hi
      exact mem_filter.mpr ⟨sub (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The raw event family is closed under simultaneous sign reversal.
A witness can be paired with another orientation on the same support. -/
def SymmetricFamily (bad : ι → Finset (Config V)) (F : Finset ι)
    (S : ι → Finset V) : Prop :=
  ∀ i ∈ F, ∃ j ∈ F, S i = S j ∧ ∀ x, flip (fun _ => True) x ∈ bad i → x ∈ bad j

/-- Each support is contained in one block. -/
def WithinBlocks {β : Type} (q : V → β) (F : Finset ι) (S : ι → Finset V) : Prop :=
  ∀ i ∈ F, ∀ u ∈ S i, ∀ v ∈ S i, q u = q v

theorem SymmetricFamily.away [DecidableEq V] (h : SymmetricFamily bad F S) :
    SymmetricFamily bad (PredictableSigns.away F S T) S := by
  intro i hi
  obtain ⟨hiF, hd⟩ := mem_filter.mp hi
  obtain ⟨j, hj, he, hp⟩ := h i hiF
  exact ⟨j, mem_filter.mpr ⟨hj, he ▸ hd⟩, he, hp⟩

variable [Fintype V] [LinearOrder V] {g : Decision V} {a : V → ℝ}

theorem Localized.free (h : Localized bad F S) : FreeOn (avoid bad (away F S T)) T := by
  intro x hx y hy
  apply mem_avoid.mpr
  intro i hi hbad
  apply mem_avoid.mp hx i hi
  obtain ⟨hiF, hd⟩ := mem_filter.mp hi
  exact h i hiF y x (fun v hv => hy v (Finset.disjoint_left.mp hd hv)) hbad

/-- The conditioned product after deletion has mean exactly one. -/
theorem mean_after_deletion (hg : Predictable g) (hs : Localized bad F S)
    (hA : (avoid bad (away F S T)).Nonempty) (a : V → ℝ) :
    mean (avoid bad (away F S T)) (gain g a T) = 1 :=
  mean_free hg hA hs.free a

/-- Avoidance of a symmetric, block-local family is invariant under an
arbitrary whole-block reversal, even for paired asymmetric witnesses. -/
theorem Localized.reverse_block {β : Type} {q : V → β} (h : Localized bad F S)
    (hs : SymmetricFamily bad F S) (hb : WithinBlocks q F S) (v : V)
    (x : Config V) (hx : x ∈ avoid bad F) :
    flip (fun w => q w = q v) x ∈ avoid bad F := by
  apply mem_avoid.mpr
  intro i hi hbad
  by_cases hh : ∃ w ∈ S i, q w = q v
  · obtain ⟨w, hw, hq⟩ := hh
    obtain ⟨j, hj, _, hp⟩ := hs i hi
    apply mem_avoid.mp hx j hj
    apply hp x
    refine h i hi _ _ ?_ hbad
    intro u hu
    have he := (hb i hi u hu w hw).trans hq
    simp [flip, he]
  · apply mem_avoid.mp hx i hi
    refine h i hi _ _ ?_ hbad
    intro u hu
    exact if_neg (show q u ≠ q v from fun he => hh ⟨u, hu, he⟩)

/-- For a separated set of tests no deletion is needed. -/
theorem separated_mean {β : Type} [LinearOrder β] {q : V → β}
    (hg : Predictable g) (hs : Localized bad F S) (hsym : SymmetricFamily bad F S)
    (hb : WithinBlocks q F S) (hA : (avoid bad F).Nonempty)
    (hq : Monotone q) (hsep : Set.InjOn q T) (heven : EvenDecision q g T)
    (a : V → ℝ) : mean (avoid bad F) (gain g a T) = 1 :=
  mean_separated hg hA hq hsep heven (fun v _ => hs.reverse_block hsym hb v) a

variable [DecidableEq ι]

private theorem tilt_of_identity
    (h : Charges bad F c) (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2)
    (hτ : ∀ v ∈ T, (∑ i ∈ F with v ∈ S i, c i) ≤ τ)
    {f : Config V → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hm : mean (avoid bad (away F S T)) f = 1) :
    mean (avoid bad F) f ≤ Real.exp (2 * τ * T.card) := by
  have hcost := omitted_le (fun i hi => (hc i hi).1) hτ
  have hr := h.reinsert_exp (away_subset (S := S) (T := T)) hc (fun x _ => hf x)
  rw [hm, mul_one] at hr
  refine hr.trans (Real.exp_monotone ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcost (by norm_num)

/-- All distinct test sites, with charges supplied as conditional bounds.
There is no separation hypothesis. -/
theorem tilted_mean (hg : Predictable g) (hs : Localized bad F S)
    (h : Charges bad F c) (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2)
    (hτ : ∀ v ∈ T, (∑ i ∈ F with v ∈ S i, c i) ≤ τ)
    (ha : ∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) :
    mean (avoid bad F) (gain g a T) ≤ Real.exp (2 * τ * T.card) := by
  have hA := h.nonempty (fun i hi => by linarith [(hc i hi).2])
  apply tilt_of_identity h hc hτ (gain_nonneg ha g)
  exact mean_after_deletion hg hs (hA.mono (avoid_anti away_subset)) a

/-- Local tests T pay the deletion cost. Additional tests U in isolated
blocks add no charge, as needed for a local prefix and a separated
external witness. -/
theorem tilted_mixed {β : Type} [LinearOrder β] {q : V → β} {U : Finset V}
    (hg : Predictable g) (hs : Localized bad F S) (hsym : SymmetricFamily bad F S)
    (hb : WithinBlocks q F S) (hq : Monotone q)
    (hsep : Isolated q T U) (heven : EvenDecision q g U)
    (h : Charges bad F c) (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2)
    (hτ : ∀ v ∈ T, (∑ i ∈ F with v ∈ S i, c i) ≤ τ)
    (ha : ∀ v ∈ T ∪ U, -1 ≤ a v ∧ a v ≤ 1) :
    mean (avoid bad F) (gain g a (T ∪ U)) ≤ Real.exp (2 * τ * T.card) := by
  have hA := h.nonempty (fun i hi => by linarith [(hc i hi).2])
  have hs' : Localized bad (away F S T) S := fun i hi => hs i (away_subset hi)
  have hb' : WithinBlocks q (away F S T) S := fun i hi => hb i (away_subset hi)
  apply tilt_of_identity h hc hτ (gain_nonneg ha g)
  apply mean_mixed hg (hA.mono (avoid_anti away_subset)) hs.free hq hsep heven
  exact fun v _ => hs'.reverse_block hsym.away hb' v

end Supports


#print axioms reflected_product
#print axioms sign_or_zero
#print axioms mean_free
#print axioms mean_raw
#print axioms raw_witness_bound
#print axioms mean_after_deletion
#print axioms Charges.nonempty
#print axioms Charges.reinsert
#print axioms Charges.reinsert_exp
#print axioms separated_mean
#print axioms tilted_mean
#print axioms tilted_mixed

end PredictableSigns
