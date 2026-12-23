import GeoLabelMatrixLow

/-!
# Matrix completion cost at a linear cutoff

The overhead from rounding the matrix modulus and from parity is
charged once per missing fourth-power index. The square of the number
of these indices is at most the cutoff. This keeps the coefficient of
the linear term at 2sA, where s is the dimension and A bounds the
growth of the logarithm of the modulus. In particular the term 2s
does not enter the required lower bound on L.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open MatrixLabel Finset Real
open scoped Classical

variable {α σ γ : Type} [Fintype σ] {P : α → Prop}
  (M : GeoLabel.Table σ γ) {A u : ℝ} {m : ℕ}

def slope (s : ℕ) (A : ℝ) := 2*(s:ℝ)*A
def overhead (s : ℕ) := 1 + 2*(s:ℝ)
def completionRate (s : ℕ) (A : ℝ) := slope s A + 144002

theorem matrix_value (ha : M.Sized A) (x : α → ℕ) (j : ℕ) (hj : M.first ≤ j) :
    GeoLabel.Bits P (fun a => M.value (x a) 0 0 j)
      (overhead (Fintype.card σ) + slope (Fintype.card σ) A * (j:ℝ)^3) := by
  let S := M.scale j
  let Y := fun a => M.sample (x a) 0 0 j
  have hq := S.qpos
  have hq' : 0 < (S.Q:ℝ) := Nat.cast_pos.mpr hq
  have hF : S.F ≤ S.Q := (Nat.le_mul_of_pos_left S.F S.ppos).trans S.product
  have hx : Cost P (fun a => (Y a).x S 0) (S.Q ^ Fintype.card σ) :=
    Cost.power (fun i => Cost.bounded (fun a _ => (Y a).x_range S 0 i))
  have hz : Cost P (fun a => (Y a).z S 0) (S.Q ^ Fintype.card σ) := by
    apply Cost.power
    intro i
    refine (Cost.modulo (P:=P) (fun a =>
      ⌊units S.F S.Q (dot ((Y a).Y S 0 i) ((Y a).x S 0))⌋) S.fpos).bound hF
  have hp : Cost P (fun a => (Y a).grid.parity 0) 2 :=
    Cost.modulo (fun a => (Y a).grid.ticks 0) (by decide)
  have h := GeoLabel.Bits.of_count
    (Nat.mul_pos (Nat.pow_pos hq) (Nat.mul_pos (Nat.pow_pos hq) (by decide)))
    (hx.pair (hz.pair hp))
  apply h.bound
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by norm_num),
    logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  have hb : logb 2 S.Q ≤ 1 + A*(j:ℝ)^3 := ha.2 j hj
  unfold overhead slope
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (Fintype.card σ))]

omit [Fintype σ] in
theorem missing_bounds (hu : 1 ≤ u) :
    ((M.missing u).card:ℝ)^2 ≤ u ∧ ∑ j ∈ M.missing u, (j:ℝ)^3 ≤ u := by
  let S := M.missing u
  rcases S.eq_empty_or_nonempty with he|hne
  · change (S.card:ℝ)^2 ≤ u ∧ ∑ j ∈ S, (j:ℝ)^3 ≤ u
    simp [he,zero_le_one.trans hu]
  let b := S.max' hne
  have hb : b ∈ M.missing u := S.max'_mem hne
  have hb' : (b:ℝ)^4 < u := by exact_mod_cast (M.missing_iff.mp hb).2
  have hb₁ : 1 ≤ (b:ℝ) := by exact_mod_cast M.positive.trans (M.missing_iff.mp hb).1
  have hs : S ⊆ Icc 1 b := fun j hj =>
    mem_Icc.mpr ⟨M.positive.trans (M.missing_iff.mp hj).1,S.le_max' j hj⟩
  have hc : (S.card:ℝ) ≤ b := Nat.cast_le.mpr
    ((card_le_card hs).trans (by rw [Nat.card_Icc]; omega))
  refine ⟨(pow_le_pow_left₀ (Nat.cast_nonneg _) hc _).trans
    ((pow_le_pow_right₀ hb₁ (by decide : 2 ≤ 4)).trans hb'.le),?_⟩
  calc
    _ ≤ ∑ _j ∈ S, (b:ℝ)^3 := sum_le_sum (fun j hj =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (S.le_max' j hj)) _)
    _ = (S.card:ℝ) * (b:ℝ)^3 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (b:ℝ) * (b:ℝ)^3 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (b:ℝ)^4 := by ring
    _ ≤ _ := hb'.le

theorem low_matrix (ha : M.Sized A) (hu : 1 ≤ u) (ht : u ≤ m)
    (hm : (10000 * overhead (Fintype.card σ))^2 ≤ m)
    (x : α → ℕ) (hv : ∀ a, P a → ∀ b, P b →
      M.upper u x (fun _ => 0) a 0 = M.upper u x (fun _ => 0) b 0) :
    GeoLabel.Bits P (fun a => M.letters x (fun _ => 0) a 0)
      ((m:ℝ)/10000 + slope (Fintype.card σ) A * u) := by
  let s := Fintype.card σ
  let J := M.missing u
  let f := fun a (j : ↥J) => M.value (x a) 0 0 j.val
  have h := GeoLabel.Bits.product (P:=P) (v:=f)
    (u:=fun j => overhead s + slope s A * (j.val:ℝ)^3)
    (fun j => matrix_value M ha x j.val (M.missing_iff.mp j.property).1)
  change GeoLabel.Bits P f (∑ j : ↥J, (overhead s + slope s A * (j.val:ℝ)^3)) at h
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_sum,
    sum_coe_sort J (fun j => (j:ℝ)^3)] at h
  obtain ⟨hc,hs⟩ := missing_bounds M hu
  have he : 10000 * overhead s * J.card ≤ (m:ℝ) := by
    apply (sq_le_sq₀ (show 0 ≤ 10000 * overhead s * J.card by unfold overhead; positivity)
      (Nat.cast_nonneg m)).mp
    rw [mul_pow,sq (m:ℝ)]
    exact mul_le_mul hm (hc.trans ht) (sq_nonneg _) (Nat.cast_nonneg _)
  have ho : (J.card:ℝ) * overhead s ≤ (m:ℝ)/10000 := by linarith only [he]
  have hn : 0 ≤ slope s A := by
    have := ha.1
    unfold slope
    positivity
  apply (h.bound (add_le_add ho (mul_le_mul_of_nonneg_left hs hn))).determines
  intro a ha' b hb heq
  funext j hj
  by_cases hr : u ≤ ((j^4:ℕ):ℝ)
  · exact congrFun (congrFun (congrFun (hv a ha' b hb) j) hj) hr
  · exact congrFun heq ⟨j,M.missing_iff.mpr ⟨hj,lt_of_not_ge hr⟩⟩

theorem rate_of_dimension {s : ℕ} (hs : 0 < s) {c : ℝ} :
    completionRate s (4*c/s) = 8*c + 144002 := by
  have hh : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  unfold completionRate slope
  field_simp
  ring

#print axioms matrix_value
#print axioms missing_bounds
#print axioms low_matrix
#print axioms rate_of_dimension

end SentinelGrid
