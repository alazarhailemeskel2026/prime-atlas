import LabelPrefixCharge

/-!
# The gain product and the divisor correction

The product of stage factors over all allowed observations agrees with
the product over the ordered positions of any realizing progression,
including when positions are omitted. Its normalization uses the log
weight D determined by the record. Splitting off the newest stage
gives exactly the coefficient used by the weighted predecessor sum.
-/

set_option autoImplicit false
open Finset Erdos1183.CubicLabel
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V W X : Type} {N : ℕ} {K : Keys L V N} {F : Family K W X}
  [Fintype X] {i : ℕ}

namespace Family
variable (F)

/-- The correction exponent on the observed divisor classes only. -/
def D (w : F.Record i) := ∑ j ∈ Icc 1 i, logWeight (K.Q j) (F.divisor w j)

theorem D_read (i : ℕ) (a : X) :
    F.D (F.read i a) = ∑ j ∈ Icc 1 i, logWeight (K.Q j) (level (K.Q j) (F.step a)) :=
  sum_congr rfl (fun _ hj => congrArg _ (F.divisor_read i a hj))

@[simp] theorem D_zero (w : F.Record 0) : F.D w = 0 := by simp [D]

theorem D_succ (w : F.Record (i+1)) :
    F.D w = F.D (F.cut i w) + Real.logb 2 (F.cost w) := by
  have he : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by
    ext a
    simp only [mem_Icc,mem_insert]
    omega
  unfold D
  rw [he,sum_insert (by simp),add_comm]
  exact congrArg (· + Real.logb 2 (F.cost w)) (sum_congr rfl
    (fun _ hj => congrArg _ (F.divisor_cut w hj).symm))

theorem factor_D_succ (w : F.Record (i+1)) :
    (2:ℝ)^(-F.D w) = (2:ℝ)^(-F.D (F.cut i w)) * (F.cost w)⁻¹ := by
  rw [F.D_succ,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_neg (by norm_num : (0:ℝ)≤2) (Real.logb 2 (F.cost w)),
    Real.rpow_logb (by norm_num) (by norm_num) (F.cost_pos _)]

#print axioms D_read
#print axioms factor_D_succ
end Family

namespace Group

variable (G : Group F) (g : ℕ → V → ℝ)

def product (w : F.Record i) := ∏ r ∈ range (i+1), ∏ v ∈ G.anchor (F.cut r w), g r v

def Y (w : F.Record i) := G.product g w * (2:ℝ)^(-F.D w)

/-- Prior weight before the current factors are revealed. -/
def prior : ∀ {i}, F.Record i → ℝ
  | 0,_ => 1
  | i+1,w => before (i := i) (G.Y g) w

theorem recover (w : F.Record i) :
    G.Y g w * (2:ℝ)^(F.D w) = G.product g w := by
  rw [Y,mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    neg_add_cancel,Real.rpow_zero,mul_one]

theorem product_succ (w : F.Record (i+1)) :
    G.product g w = G.product g (F.cut i w) * ∏ v ∈ G.anchor w, g (i+1) v := by
  rw [product,prod_range_succ,F.cut_self]
  apply congrArg (· * ∏ v ∈ G.anchor w, g (i+1) v)
  apply prod_congr rfl
  intro j hj
  rw [F.cut_cut (Nat.le_of_lt_succ (mem_range.mp hj))]

@[simp] theorem prior_zero (w : F.Record 0) : G.prior g w = 1 := rfl

theorem prior_succ (w : F.Record (i+1)) : G.prior g w = before (G.Y g) w := rfl

theorem gain_step (w : F.Record i) :
    G.Y g w = G.prior g w * ∏ v ∈ G.anchor w, g i v := by
  cases i with
  | zero => simp [Y,product]
  | succ i =>
    rw [prior_succ,before,Y,Y,G.product_succ,F.factor_D_succ]
    ring

theorem eligible_step (w : F.Record i) (eligible : V → Prop)
    (hinactive : ∀ v ∈ G.anchor w, ¬ eligible v → g i v = 1) :
    G.Y g w = G.prior g w * ∏ v ∈ G.sites eligible w, g i v := by
  rw [G.gain_step]
  exact congrArg (G.prior g w * ·) (prod_subset (G.sites_sub eligible w)
    (fun v hv hev => hinactive v hv fun he => hev (G.mem_sites.mpr ⟨hv,he⟩))).symm

theorem Y_pos (h : ∀ r v, 0 < g r v) (w : F.Record i) : 0 < G.Y g w :=
  mul_pos (prod_pos (fun r _ => prod_pos (fun v _ => h r v))) (by positivity)

theorem prior_pos (h : ∀ r v, 0 < g r v) (w : F.Record i) : 0 < G.prior g w := by
  cases i with
  | zero => exact zero_lt_one
  | succ i => exact mul_pos (G.Y_pos g h _) (inv_pos.mpr (F.cost_pos w))

theorem ordered_stage (hd : F.Distinct) (a : X) {k : ℕ}
    (hlen : F.len (F.base a) = k) (O : Finset (Fin k))
    (ho : ∀ l : Fin k, l ∉ O ↔ F.letter (F.base a) l.val ∈ G.allowed (F.base a)) (r : ℕ) :
    (∏ l ∈ univ \ O, g r (K.site r (F.pos a l.val))) =
      ∏ v ∈ G.anchor (F.read r a), g r v := by
  have h : Set.InjOn (F.value (F.read r a)) (G.placed (F.root (F.read r a))) :=
    (F.value_inj hd _).mono (filter_subset _ _)
  rw [anchor,prod_image h,F.root_read]
  apply prod_bij (fun l _ => l.val)
  · intro l hl
    exact G.mem_placed.mpr ⟨by rw [hlen]; exact l.isLt,(ho l).mp (mem_sdiff.mp hl).2⟩
  · intro l _ l' _ he
    exact Fin.ext he
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := G.mem_placed.mp hz
    exact ⟨⟨z,by rwa [← hlen]⟩,mem_sdiff.mpr
      ⟨mem_univ _,(ho _).mpr hz₂⟩,rfl⟩
  · intro l _
    exact congrArg _ (F.value_read r a (by rw [hlen]; exact l.isLt)).symm

/-- The product over original ordered positions with its omission mask.
The stage set can be larger than the requested prefix. -/
theorem ordered_product (hd : F.Distinct) (a : X) {j k : ℕ}
    (hlen : F.len (F.base a) = k) (T : Finset ℕ) (ht : ∀ r ≤ j, r ∈ T)
    (O : Finset (Fin k))
    (ho : ∀ l : Fin k, l ∉ O ↔ F.letter (F.base a) l.val ∈ G.allowed (F.base a)) :
    (∏ r ∈ T.filter (fun r => r ≤ j), ∏ l ∈ univ \ O,
      g r (K.site r (F.pos a l.val))) =
        G.Y g (F.read j a) * (2:ℝ)^(F.D (F.read j a)) := by
  have hT : T.filter (fun r => r ≤ j) = range (j+1) := by
    ext r
    simp only [mem_range,mem_filter,Nat.lt_succ_iff]
    exact ⟨And.right,fun h => ⟨ht _ h,h⟩⟩
  rw [G.recover,hT,product]
  apply prod_congr rfl
  intro r hr
  rw [F.cut_read (Nat.le_of_lt_succ (mem_range.mp hr))]
  exact G.ordered_stage g hd a hlen O ho r

#print axioms gain_step
#print axioms eligible_step
#print axioms ordered_product
end Group
end LabelPrefix
