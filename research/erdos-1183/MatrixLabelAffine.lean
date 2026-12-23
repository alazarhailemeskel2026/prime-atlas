import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The affine comparison lemma

Section 11 uses joint signs of real affine functions to count exact floor
patterns. This file proves the sharp upper bound including all zero signs,
in an arbitrary finite-dimensional real parameter space. In particular the
parameters of a word need not be independent or range over a full box.
The proof counts the fibers of deletion of one comparison. A fiber with
two or more signs meets the zero hyperplane, where the dimension drops.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset SignType
noncomputable section

/-- Number in the affine comparison bound for N comparisons in dimension r. -/
def regions (N r : ℕ) : ℕ := ∑ i ∈ range (r + 1), 2 ^ i * N.choose i

@[simp] theorem regions_zero (r : ℕ) : regions 0 r = 1 := by
  unfold regions
  rw [sum_range_succ']
  simp [Nat.choose_eq_zero_of_lt]

theorem regions_mono {N M : ℕ} (h : N ≤ M) (r : ℕ) :
    regions N r ≤ regions M r := by
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose i h)

theorem regions_succ (N r : ℕ) :
    regions (N + 1) (r + 1) = regions N (r + 1) + 2 * regions N r := by
  unfold regions
  rw [sum_range_succ' (fun i => 2 ^ i * (N + 1).choose i) (r + 1),
    sum_range_succ' (fun i => 2 ^ i * N.choose i) (r + 1)]
  simp_rw [Nat.choose_succ_succ', Nat.choose_zero_right, mul_add, sum_add_distrib]
  have h : (∑ i ∈ range (r + 1), 2 ^ (i + 1) * N.choose i) =
      2 * ∑ i ∈ range (r + 1), 2 ^ i * N.choose i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ']; ring
  rw [h]
  omega

/-- A convenient polynomial majorant for fixed dimension. -/
theorem regions_le (N r : ℕ) : regions N r ≤ (r + 1) * (2 * N + 1) ^ r := by
  calc
    regions N r ≤ ∑ _i ∈ range (r + 1), (2 * N + 1) ^ r := by
      apply sum_le_sum
      intro i hi
      calc
        2 ^ i * N.choose i ≤ 2 ^ i * N ^ i := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
        _ = (2 * N) ^ i := (mul_pow _ _ _).symm
        _ ≤ (2 * N + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ _) _
        _ ≤ (2 * N + 1) ^ r := Nat.pow_le_pow_right (by omega)
          (Nat.lt_succ_iff.mp (mem_range.mp hi))
    _ = _ := by rw [sum_const, smul_eq_mul, card_range]

theorem sign_le_iff {x y : ℝ} (h : sign x = sign y) : x ≤ 0 ↔ y ≤ 0 := by
  rw [← sign_nonpos_iff, h, sign_nonpos_iff]

theorem sign_nonneg_iff {x y : ℝ} (h : sign x = sign y) : 0 ≤ x ↔ 0 ≤ y := by
  rw [← _root_.sign_nonneg_iff, h, _root_.sign_nonneg_iff]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The affine identity, convenient for comparison formulas in coordinates. -/
def IsAffine (f : V → ℝ) : Prop :=
  ∀ (x y : V) (t : ℝ), f (x + t • y) = f x + t * (f y - f 0)

namespace IsAffine

variable {f : V → ℝ}

theorem add (hf : IsAffine f) (x y : V) : f (x + y) = f x + (f y - f 0) := by
  simpa only [one_smul, one_mul] using hf x y 1

/-- The linear part of an affine function. -/
def part (hf : IsAffine f) : V →ₗ[ℝ] ℝ where
  toFun x := f x - f 0
  map_add' x y := by rw [hf.add]; ring
  map_smul' t y := by
    change f (t • y) - f 0 = t * (f y - f 0)
    simpa only [zero_add, add_sub_cancel_left] using
      congrArg (fun u => u - f 0) (hf 0 y t)

theorem translate (hf : IsAffine f) (w : V) (K : Submodule ℝ V) :
    IsAffine (fun x : K => f (w + (x : V))) := by
  intro x y t
  change f (w + ((x : V) + t • (y : V))) =
    f (w + (x : V)) + t * (f (w + (y : V)) - f (w + 0))
  rw [← add_assoc, hf, hf.add w (y : V), add_zero]
  ring

theorem combine (hf : IsAffine f) (x y : V) {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have h := hf 0 x a
  rw [zero_add] at h
  rw [hf, h]
  linear_combination -(f 0) * hab

end IsAffine

private theorem same_sign {A B a b : ℝ} (h : sign A = sign B)
    (ha : 0 < a) (hb : 0 < b) : sign (a * A + b * B) = sign A := by
  rcases lt_trichotomy A 0 with hn | hz | hp
  · have hn' := sign_eq_neg_one_iff.mp (h.symm.trans (sign_neg hn))
    rw [sign_neg (add_neg (mul_neg_of_pos_of_neg ha hn) (mul_neg_of_pos_of_neg hb hn')),
      sign_neg hn]
  · have hz' := sign_eq_zero_iff.mp (h.symm.trans (sign_eq_zero_iff.mpr hz))
    simp [hz, hz']
  · have hp' := sign_eq_one_iff.mp (h.symm.trans (sign_pos hp))
    rw [sign_pos (add_pos (mul_pos ha hp) (mul_pos hb hp')), sign_pos hp]

private theorem cross_neg_pos {f : V → ℝ} (hf : IsAffine f) {x y : V}
    (hx : f x < 0) (hy : 0 < f y) :
    ∃ z : V, f z = 0 ∧
      ∀ g : V → ℝ, IsAffine g → sign (g x) = sign (g y) → sign (g z) = sign (g x) := by
  let a := f y / (f y - f x)
  let b := -f x / (f y - f x)
  have hd : 0 < f y - f x := sub_pos.mpr (hx.trans hy)
  have ha : 0 < a := div_pos hy hd
  have hb : 0 < b := div_pos (neg_pos.mpr hx) hd
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
  refine ⟨a • x + b • y, ?_, fun g hg h => ?_⟩
  · rw [hf.combine x y hab]
    unfold a b
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    ring
  · rw [hg.combine x y hab]
    exact same_sign h ha hb

/-- Two different new signs over the same old signs give a point on the
new hyperplane with the same old signs, including any equality constraints. -/
private theorem cross {f : V → ℝ} (hf : IsAffine f) {x y : V}
    (hxy : sign (f x) ≠ sign (f y)) :
    ∃ z : V, f z = 0 ∧
      ∀ g : V → ℝ, IsAffine g → sign (g x) = sign (g y) → sign (g z) = sign (g x) := by
  rcases lt_trichotomy (f x) 0 with hx | hx | hx
  · rcases lt_trichotomy (f y) 0 with hy | hy | hy
    · exact (hxy ((sign_neg hx).trans (sign_neg hy).symm)).elim
    · exact ⟨y, hy, fun _ _ h => h.symm⟩
    · exact cross_neg_pos hf hx hy
  · exact ⟨x, hx, fun _ _ _ => rfl⟩
  · rcases lt_trichotomy (f y) 0 with hy | hy | hy
    · obtain ⟨z,hz,h⟩ := cross_neg_pos hf hy hx
      exact ⟨z, hz, fun g hg he => (h g hg he.symm).trans he.symm⟩
    · exact ⟨y, hy, fun _ _ h => h.symm⟩
    · exact (hxy ((sign_pos hx).trans (sign_pos hy).symm)).elim

variable {ι : Type*}

/-- The joint sign vector on the selected comparisons. -/
def signature (s : Finset ι) (f : ι → V → ℝ) (x : V) : s → SignType :=
  fun i => sign (f i x)

/-- All realized sign patterns, counting exact equalities separately. -/
def patterns (s : Finset ι) (f : ι → V → ℝ) : Finset (s → SignType) := by
  classical
  exact univ.filter fun p => ∃ x : V, signature s f x = p

omit [AddCommGroup V] [Module ℝ V] in
theorem mem_patterns {s : Finset ι} {f : ι → V → ℝ} {p : s → SignType} :
    p ∈ patterns s f ↔ ∃ x : V, signature s f x = p := by
  classical
  simp only [patterns, mem_filter, mem_univ, true_and]

omit [AddCommGroup V] [Module ℝ V] in
private theorem patterns_step [DecidableEq ι] (s : Finset ι) (i : ι) (f : ι → V → ℝ)
    (T : Finset (s → SignType))
    (hsplit : ∀ x y, signature s f x = signature s f y →
      sign (f i x) ≠ sign (f i y) → signature s f x ∈ T) :
    (patterns (insert i s) f).card ≤ (patterns s f).card + 2 * T.card := by
  classical
  let drop : (↥(insert i s : Finset ι) → SignType) → (s → SignType) :=
    fun p j => p ⟨j.1,mem_insert_of_mem j.2⟩
  let head : (↥(insert i s : Finset ι) → SignType) → SignType :=
    fun p => p ⟨i,mem_insert_self i s⟩
  have heq {p q : ↥(insert i s : Finset ι) → SignType}
      (h : drop p = drop q) (hh : head p = head q) : p = q := by
    funext ⟨j,hj⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact hh
    · exact congrFun h ⟨j,hj⟩
  have hm : (patterns (insert i s) f).toSet.MapsTo drop (patterns s f) := by
    intro p hp
    obtain ⟨x,rfl⟩ := mem_patterns.mp hp
    exact mem_patterns.mpr ⟨x,rfl⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ b ∈ patterns s f, (1 + if b ∈ T then 2 else 0) := by
      apply sum_le_sum
      intro b _
      by_cases hb : b ∈ T
      · rw [if_pos hb]
        have hs : (univ : Finset SignType).card = 1 + 2 := by decide
        rw [← hs]
        apply card_le_card_of_injOn head (fun _ _ => mem_univ _)
        intro p hp q hq h
        exact heq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
      · rw [if_neg hb, add_zero]
        apply card_le_one.mpr
        intro p hp q hq
        obtain ⟨hp,hpb⟩ := mem_filter.mp hp
        obtain ⟨hq,hqb⟩ := mem_filter.mp hq
        have h := hpb.trans hqb.symm
        apply heq h
        obtain ⟨x,rfl⟩ := mem_patterns.mp hp
        obtain ⟨y,rfl⟩ := mem_patterns.mp hq
        by_contra hne
        exact hb (hpb ▸ hsplit x y h hne)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
        smul_eq_mul, mul_one, mul_comm _ 2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card
        fun p hp => (mem_filter.mp hp).2)) _

/-- Sharp bound including zero signs. A dimension upper bound can be used
directly, so lower-dimensional parameterizations also fit the formula. -/
theorem patterns_bound (s : Finset ι) :
    ∀ {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (f : ι → W → ℝ), (∀ i ∈ s, IsAffine (f i)) →
      ∀ r : ℕ, Module.finrank ℝ W ≤ r → (patterns s f).card ≤ regions s.card r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W _ _ _ f _ r _
    rw [card_empty, regions_zero]
    apply card_le_one.mpr
    intro a _ b _
    funext j
    exact (notMem_empty _ j.2).elim
  | @insert i s hi ih =>
    intro W _ _ _ f hf r hr
    have hfi := hf i (mem_insert_self _ _)
    have hfs : ∀ j ∈ s, IsAffine (f j) := fun j hj => hf _ (mem_insert_of_mem hj)
    have hbase := ih f hfs r hr
    rw [card_insert_of_notMem hi]
    by_cases h : ∃ x y, sign (f i x) ≠ sign (f i y)
    · obtain ⟨x,y,hxy⟩ := h
      obtain ⟨w,hw,_⟩ := cross hfi hxy
      let K := LinearMap.ker hfi.part
      have hk : K ≠ ⊤ := by
        intro htop
        have hc (v : W) : f i v = f i 0 := by
          have hv : v ∈ K := by rw [htop]; trivial
          exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        exact hxy (congrArg sign ((hc x).trans (hc y).symm))
      have hd := (Submodule.finrank_lt hk).trans_le hr
      cases r with
      | zero => exact (Nat.not_lt_zero _ hd).elim
      | succ r =>
        let g (j : ι) (v : K) := f j (w + (v : W))
        have hlow := ih g (fun j hj => (hfs j hj).translate w K) r (Nat.lt_succ_iff.mp hd)
        rw [regions_succ]
        refine le_trans (patterns_step s i f (patterns s g) ?_)
          (Nat.add_le_add hbase (Nat.mul_le_mul_left _ hlow))
        intro u v huv hne
        obtain ⟨z,hz,hco⟩ := cross hfi hne
        have hz' : z - w ∈ K := by
          apply LinearMap.mem_ker.mpr
          rw [map_sub, sub_eq_zero]
          change f i z - f i 0 = f i w - f i 0
          rw [hz,hw]
        apply mem_patterns.mpr
        refine ⟨⟨z-w,hz'⟩, ?_⟩
        funext j
        change sign (f j (w + (z - w))) = sign (f j u)
        rw [add_comm w, sub_add_cancel]
        exact hco (f j) (hfs j j.2) (congrFun huv j)
    · have hstep := patterns_step s i f ∅ (fun x y _ hne => (h ⟨x,y,hne⟩).elim)
      rw [card_empty, mul_zero, add_zero] at hstep
      exact hstep.trans (hbase.trans (regions_mono (Nat.le_succ _) _))

/-- Count any finite family of objects determined by affine comparisons
of its associated parameter vectors. -/
theorem affine_comparisons {α : Type*} [FiniteDimensional ℝ V]
    (s : Finset ι) (f : ι → V → ℝ) (hf : ∀ i ∈ s, IsAffine (f i))
    (S : Finset α) (x : α → V)
    (h : ∀ a ∈ S, ∀ b ∈ S, (∀ i ∈ s, sign (f i (x a)) = sign (f i (x b))) → a = b) :
    S.card ≤ regions s.card (Module.finrank ℝ V) := by
  refine le_trans (card_le_card_of_injOn (fun a => signature s f (x a)) ?_ ?_)
    (patterns_bound s f hf _ le_rfl)
  · exact fun a _ => mem_patterns.mpr ⟨x a,rfl⟩
  · intro a ha b hb he
    exact h a ha b hb fun i hi => congrFun he ⟨i,hi⟩

#print axioms patterns_bound
#print axioms affine_comparisons
#print axioms regions_le

end
end MatrixLabel
