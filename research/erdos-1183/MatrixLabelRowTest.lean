import MatrixLabelSample
import MatrixLabelInterpolation
import MatrixLabelSeparation

/-!
# Uniformly bounded choices of shifted cells

At any integer site, half-grid rounding moves the continuous phase by at
most half of one resolution unit. The nearest x-center is specified by
one extra bit. For each matrix entry, the difference between the rounded
observation at a second site and the unrounded cell at the first site has
bounded cost when step and frequency are fixed. These differences also
control the two nearest row centers when the observations are prescribed.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {R : ℕ} {α σ : Type*} {U : α → Prop}

/-- Standard representative in a finite coordinate. -/
def residueFin (hR : 0 < R) (z : ℤ) : Fin R :=
  ⟨(z % (R:ℤ)).toNat,by have := Int.emod_lt_of_pos z (show 0 < (R:ℤ) by omega); omega⟩

@[simp] theorem residueFin_val (hR : 0 < R) (z : ℤ) :
    ((residueFin hR z).val:ℤ) = z % (R:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residueFin_congr (hR : 0 < R) {a b : ℤ} (h : a ≡ b [ZMOD (R:ℤ)]) :
    residueFin hR a = residueFin hR b := Fin.ext (congrArg Int.toNat h.eq)

namespace Grid
variable (q : Grid) (u : ℝ) (i j : ℤ)

/-- Continuous phase measured in units of the target grid. -/
def raw : ℝ := u * (q.a - 1/2 + i*q.d)

def movement : ℝ := u * q.ticks i - q.raw u i

theorem movement_bound (hu : |u| ≤ 1) : |q.movement u i| ≤ 1/2 := by
  rw [movement,raw,← mul_sub,abs_mul]
  have h : |(q.ticks i:ℝ) - (q.a - 1/2 + i*q.d)| ≤ 1/2 := by
    rw [ticks,abs_le]
    constructor <;> linarith [Int.floor_le (q.a+i*q.d),Int.lt_floor_add_one (q.a+i*q.d)]
  exact (mul_le_mul hu h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

def bit : Fin 2 := residueFin (by decide : 0 < 2) (⌊q.raw u i+1/2⌋ - ⌊u*q.ticks i⌋)

theorem bit_formula (hu : |u| ≤ 1) :
    ((q.bit u i).val:ℤ) = ⌊q.raw u i+1/2⌋ - ⌊u*q.ticks i⌋ := by
  have hm := abs_le.mp (q.movement_bound u i hu)
  unfold movement at hm
  have hlo : ⌊u*q.ticks i⌋ ≤ ⌊q.raw u i+1/2⌋ := Int.floor_mono (by linarith)
  have hhi : ⌊q.raw u i+1/2⌋ ≤ ⌊u*q.ticks i⌋+1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  rw [bit,residueFin_val]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem bit_center (R : ℕ) (hu : |u| ≤ 1) :
    (q.cell R u i + (q.bit u i).val) % (R:ℤ) = ⌊q.raw u i+1/2⌋ % (R:ℤ) := by
  rw [q.bit_formula u i hu,cell]
  exact ((Int.mod_modEq _ (R:ℤ)).add_right _).eq.trans
    (by congr 1; ring)

def inc : ℝ := u * ((j-i:ℤ):ℝ) * q.d

def err : ℤ := ⌊u*q.ticks j⌋ - ⌊q.raw u i⌋ - ⌊q.inc u i j⌋

theorem err_bound (hu : |u| ≤ 1) : |q.err u i j| ≤ (2:ℤ) := by
  have hm := abs_le.mp (q.movement_bound u j hu)
  have he : u * q.ticks j = q.raw u i + q.inc u i j + q.movement u j := by
    unfold movement raw inc
    push_cast
    ring
  have h : |(q.err u i j:ℝ)| < 3 := by
    rw [abs_lt,err]
    push_cast
    constructor <;> linarith [Int.floor_le (q.raw u i),Int.lt_floor_add_one (q.raw u i),
      Int.floor_le (q.inc u i j),Int.lt_floor_add_one (q.inc u i j),
      Int.floor_le (u*q.ticks j),Int.lt_floor_add_one (u*q.ticks j)]
  have h' : |q.err u i j| < (3:ℤ) := by exact_mod_cast h
  omega

def unrounded (R : ℕ) := ⌊q.raw u i⌋ % (R:ℤ)

def increment (R : ℕ) := ⌊q.inc u i j⌋ % (R:ℤ)

def correction (R : ℕ) :=
  (q.unrounded u i R + q.increment u i j R + q.err u i j) / (R:ℤ)

theorem correction_bound (hR : 0 < R) (hu : |u| ≤ 1) :
    |q.correction u i j R| ≤ (4:ℤ) := by
  have hr : 0 < (R : ℤ) := by omega
  have hb (z : ℤ) : |z % (R:ℤ)| ≤ R := by
    rw [abs_of_nonneg (Int.emod_nonneg z hr.ne')]
    exact (Int.emod_lt_of_pos z hr).le
  let a := q.unrounded u i R + q.increment u i j R + q.err u i j

  have h : |a| ≤ 4*(R:ℤ) := by
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) (q.err_bound u i j hu)).trans
    unfold unrounded increment
    linarith [hb ⌊q.raw u i⌋,hb ⌊q.inc u i j⌋]
  have hr' : |(a:ℝ)| ≤ 4*(R:ℝ) := by exact_mod_cast h
  have h' : |(a:ℝ)/R| ≤ ((4:ℕ):ℝ) := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg R : 0 ≤ (R:ℝ)),div_le_iff₀ (by positivity)]
    exact_mod_cast hr'
  have hc := abs_floor_le h'
  rw [Int.floor_div_natCast,Int.floor_intCast] at hc
  exact hc

theorem shift_formula (R : ℕ) : q.cell R u j - q.unrounded u i R =
    q.increment u i j R + q.err u i j - R*q.correction u i j R := by
  let z := q.unrounded u i R + q.increment u i j R + q.err u i j
  have hz : z ≡ ⌊u*q.ticks j⌋ [ZMOD (R:ℤ)] := by
    apply Int.ModEq.trans (((Int.mod_modEq ⌊q.raw u i⌋ (R:ℤ)).add
      (Int.mod_modEq ⌊q.inc u i j⌋ (R:ℤ))).add_right (q.err u i j))
    unfold err
    unfold Int.ModEq
    congr 1
    ring
  have he := Int.emod_add_mul_ediv z (R:ℤ)
  rw [hz.eq] at he
  unfold cell correction
  unfold z at he
  linarith

end Grid

theorem shift_cost (hR : 0 < R) (q : α → Grid) (u : α → ℝ) (i j : ℤ)
    (hu : ∀ a, U a → |u a| ≤ 1)
    (hd : ∀ a, U a → ∀ b, U b → (q a).d = (q b).d ∧ u a = u b) :
    Cost U (fun a => (q a).cell R (u a) j - (q a).unrounded (u a) i R) 45 := by
  have he : Cost U (fun a => (q a).err (u a) i j) (2*2+1) :=
    Cost.interval 0 fun a ha => by rw [sub_zero]; exact (q a).err_bound _ _ _ (hu a ha)
  have hc : Cost U (fun a => (q a).correction (u a) i j R) (2*4+1) :=
    Cost.interval 0 fun a ha => by
      rw [sub_zero]
      exact (q a).correction_bound _ _ _ hR (hu a ha)

  apply (he.pair hc).determines
  intro a ha b hb h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [Grid.shift_formula,Grid.shift_formula,h₁,h₂]
  have hi : (q a).increment (u a) i j R = (q b).increment (u b) i j R := by
    unfold Grid.increment Grid.inc
    rw [(hd a ha b hb).1,(hd a ha b hb).2]
  rw [hi]

/-- The nearest row cell before rounding, at scale F. -/
def centerBin (S : Scale) (a : ℤ) := residueFin S.fpos ⌊units S.F S.Q a + 1/2⌋

private theorem center_cost (S : Scale) (v : α → ℤ) (d z : ℤ)
    (hz : ∀ a, U a → bin S.F S.Q (v a + d) = z) :
    Cost U (fun a => centerBin S (v a)) 5 := by
  let Y (a : α) := units S.F S.Q (v a)
  let D := units S.F S.Q d
  let J (a : α) := ⌊Y a + 1/2⌋ - ⌊Y a + D⌋ + ⌊D⌋
  have hJ : Cost U J (2*2+1) := by
    apply Cost.interval 0
    intro a _
    have hu : |(J a:ℝ)| < 3 := by
      rw [abs_lt]
      unfold J
      push_cast
      constructor <;> linarith [Int.floor_le (Y a + 1/2),Int.lt_floor_add_one (Y a + 1/2),
        Int.floor_le (Y a + D),Int.lt_floor_add_one (Y a + D),
        Int.floor_le D,Int.lt_floor_add_one D]

    have h' : |J a| < (3:ℤ) := by exact_mod_cast hu
    rw [sub_zero]
    omega
  have h (a : α) (ha : U a) :
      ⌊Y a + 1/2⌋ ≡ J a + z - ⌊D⌋ [ZMOD (S.F:ℤ)] := by
    have he : units S.F S.Q (v a + d) = Y a + D := by
      unfold Y D units
      rw [Int.cast_add,mul_add]
    rw [← hz a ha,bin,he]
    apply Int.ModEq.trans _
      (((Int.mod_modEq ⌊Y a+D⌋ (S.F:ℤ)).add_left (J a)).sub_right ⌊D⌋).symm
    unfold J Int.ModEq
    congr 1
    ring
  apply hJ.determines
  intro a ha b hb hab
  apply residueFin_congr
  have he := h a ha
  rw [hab] at he
  exact he.trans (h b hb).symm

namespace Sample

variable (M : Sample σ) (S : Scale) (i j : ℤ)

/-- The unrounded grid row at the base site i. -/
def baseRow (a l : σ) : Fin S.P :=
  residueFin S.ppos ⌊M.grid.raw (M.zeta a l) i⌋

def difference (a l : σ) : ℤ := M.Y S j a l - ((M.baseRow S i a l).val:ℤ)

theorem difference_cost {W : Sample σ → Prop}
    (hvalid : ∀ M, W M → M.Valid)
    (hfixed : ∀ M, W M → ∀ N, W N → M.grid.d = N.grid.d ∧ M.zeta = N.zeta)
    (a l : σ) : Cost W (fun M => M.difference S i j a l) 45 := by
  have h := shift_cost (U := W) S.ppos Sample.grid (fun M => M.zeta a l) i j
    (fun M hm => (hvalid M hm).zeta_bound a l) (fun M hm N hn =>
      ⟨(hfixed M hm N hn).1,congrFun (congrFun (hfixed M hm N hn).2 a) l⟩)

  simpa only [difference,Y,baseRow,residueFin_val,Grid.unrounded] using h

variable [Fintype σ]

def rowCenter (a : σ) :=
  centerBin S (dot (fun l => ((M.baseRow S i a l).val:ℤ)) (M.x S j))

theorem rowCenter_cost {W : Sample σ → Prop}
    (hvalid : ∀ M, W M → M.Valid)
    (hfixed : ∀ M, W M → ∀ N, W N → M.grid.d = N.grid.d ∧ M.zeta = N.zeta)
    (x z : σ → ℤ) (hx : ∀ M, W M → M.x S j = x) (hz : ∀ M, W M → M.z S j = z) :
    Cost W (fun M => M.rowCenter S i j)
      ((45^Fintype.card σ * 5)^Fintype.card σ) := by
  apply Cost.power
  intro a
  have hdiff : Cost W (fun M => M.difference S i j a) (45^Fintype.card σ) :=
    Cost.power fun l => difference_cost S i j hvalid hfixed a l
  apply hdiff.branch
  intro Δ
  let y (M : Sample σ) (l : σ) := ((M.baseRow S i a l).val:ℤ)
  let v (M : Sample σ) := dot (y M) (M.x S j)
  apply center_cost S v (dot Δ x) (z a)
  intro M hM
  have he : v M + dot Δ x = dot (M.Y S j a) (M.x S j) := by
    rw [← hx M hM.1,← hM.2]
    unfold v dot
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    unfold y difference
    ring
  rw [he]
  exact congrFun (hz M hM.1) a

end Sample

#print axioms Grid.bit_center
#print axioms shift_cost
#print axioms Sample.rowCenter_cost

end
end MatrixLabel

/-!
# The separated two-observation test on one matrix row

The discrete function is a product of two cell tests. Its frequencies
are grid dot products with integral linear combinations of the observed
vectors. At every nondiagonal frequency a separated coordinate supplies
the saving F⁻². Interpolation then gives a continuous nonnegative test
with the required mean and degree and polynomial coefficient sum.
-/

set_option autoImplicit false

universe u
namespace MatrixLabel.Fourier
open MatrixFreq Finset
noncomputable section

variable {σ : Type u} {P F : ℕ}

abbrev Duo (F : ℕ) := Pair F × Pair F

def bothZero (p : Duo F) : Prop := mode p.1 = 0 ∧ mode p.2 = 0

instance (p : Duo F) : Decidable (bothZero p) := by unfold bothZero; infer_instance

def outer (z z' : ℝ) (p : Duo F) := coef z p.1 * coef z' p.2

theorem outer_mass (hF : 0 < F) (z z' : ℝ) :
    ∑ p : Duo F, ‖outer z z' p‖ = weight^2 := by
  rw [Fintype.sum_prod_type]
  simp only [outer,norm_mul]
  have h := congrArg₂ (fun x y : ℝ => x*y) (coef_mass hF z) (coef_mass hF z')
  simpa only [sum_mul_sum,sq] using h

private theorem diag_coef (hF : 0 < F) (z : ℝ) :
    ∑ p : Pair F, (if mode p = 0 then ‖coef z p‖ else 0) = weight / F := by
  simp only [Fintype.sum_prod_type,mode_zero,coef_norm]
  simp only [sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,amp]
  field_simp

theorem outer_diag (hF : 0 < F) (z z' : ℝ) :
    ∑ p : Duo F, (if bothZero p then ‖outer z z' p‖ else 0) = (weight / F)^2 := by
  have he := congrArg₂ (fun x y : ℝ => x*y) (diag_coef hF z) (diag_coef hF z')
  dsimp only at he
  rw [Fintype.sum_prod_type,sq]
  apply Eq.trans _ he
  rw [sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    by_cases ha : mode a = 0 <;> by_cases hb : mode b = 0 <;>
      simp [bothZero,outer,ha,hb]

def point (y : σ → Fin P) (l : σ) : ℤ := (y l).val

variable (S : Scale) (x x' : σ → ℤ) (z z' : ℝ)

def direction (p : Duo S.F) (l : σ) : ℝ :=
  ((mode p.1 * x l + mode p.2 * x' l : ℤ):ℝ) / S.Q

variable [Fintype σ]

def rowWeight (y : σ → Fin S.P) : ℝ :=
  kernel S.F ((dot (point y) x:ℝ)/S.Q-z) *
    kernel S.F ((dot (point y) x':ℝ)/S.Q-z')

theorem rowWeight_nonneg (y : σ → Fin S.P) : 0 ≤ rowWeight S x x' z z' y :=
  mul_nonneg (kernel_nonneg _ _) (kernel_nonneg _ _)

theorem rowWeight_lower (y : σ → Fin S.P)
    (h : 1 ≤ kernel S.F ((dot (point y) x:ℝ)/S.Q-z))
    (h' : 1 ≤ kernel S.F ((dot (point y) x':ℝ)/S.Q-z')) :
    1 ≤ rowWeight S x x' z z' y :=
  one_le_mul_of_one_le_of_one_le h h'

theorem rowWeight_expand (y : σ → Fin S.P) :
    (rowWeight S x x' z z' y : ℂ) =
      ∑ p : Duo S.F, outer z z' p * wave y (direction S x x' p) := by
  rw [Fintype.sum_prod_type,rowWeight,Complex.ofReal_mul,kernel_expand,kernel_expand,
    sum_mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_mul_mul_comm,← chi_add,outer,wave]
  congr 2
  simp only [dot,point,direction,Int.cast_sum,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    div_eq_mul_inv,sum_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

variable [DecidableEq σ]

theorem wave_sum (P : ℕ) (v : σ → ℝ) :
    ∑ y : σ → Fin P, wave y v = ∏ l, dirichlet P (v l) := by
  simp only [wave,chi_sum,dirichlet_fin,Fintype.prod_sum]

theorem rowWeight_sum : ((∑ y, rowWeight S x x' z z' y : ℝ) : ℂ) =
    ∑ p : Duo S.F, outer z z' p * ∏ l, dirichlet S.P (direction S x x' p l) := by
  simp only [Complex.ofReal_sum,rowWeight_expand]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [← mul_sum,wave_sum]

omit [Fintype σ] [DecidableEq σ] in
private theorem separated_coord (h : Separated S x x') (hF : S.F^4 ≤ S.P)
    (p : Duo S.F) (hp : ¬ bothZero p) :
    ∃ l, (S.F:ℝ)^2 * ‖dirichlet S.P (direction S x x' p l)‖ ≤ S.P := by
  have hne : mode p.1 ≠ 0 ∨ mode p.2 ≠ 0 := by
    by_contra! hne
    exact hp hne
  obtain ⟨l,hl⟩ := h _ _ (mode_lt p.1) (mode_lt p.2) hne
  refine ⟨l,?_⟩
  let v := direction S x x' p l

  have hP : 0 < (S.P:ℝ) := by exact_mod_cast S.ppos
  have hd : 1/(2*Real.sqrt S.P) ≤ distZ v := hl ⌊v+1/2⌋
  rw [div_le_iff₀ (by positivity)] at hd
  have hD : ‖dirichlet S.P v‖ ≤ Real.sqrt S.P := by
    have h₁ := mul_le_mul_of_nonneg_right hd (norm_nonneg (dirichlet S.P v))
    have h₂ := mul_le_mul_of_nonneg_left (dirichlet_dist S.P v) (Real.sqrt_nonneg S.P)
    linarith
  have hf : (S.F:ℝ)^2 ≤ Real.sqrt S.P := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),← pow_mul,Real.sq_sqrt hP.le]
    exact_mod_cast hF
  exact (mul_le_mul hf hD (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hP.le)

private theorem direction_sum (h : Separated S x x') (hF : S.F^4 ≤ S.P)
    (p : Duo S.F) :
    ‖outer z z' p * ∏ l, dirichlet S.P (direction S x x' p l)‖ ≤
      (if bothZero p then ‖outer z z' p‖ else 0)*(S.P:ℝ)^Fintype.card σ +
        ‖outer z z' p‖*((S.P:ℝ)^Fintype.card σ/(S.F:ℝ)^2) := by
  let f (l : σ) := ‖dirichlet S.P (direction S x x' p l)‖
  have hf (l : σ) : 0 ≤ f l := norm_nonneg _
  have hb (T : Finset σ) : ∏ l ∈ T, f l ≤ ∏ _l ∈ T, (S.P:ℝ) :=
    prod_le_prod (fun l _ => hf l) (fun _ _ => dirichlet_bound _ _)
  have hf' : 0 < (S.F:ℝ) := by exact_mod_cast S.fpos
  rw [norm_mul,norm_prod]

  change ‖outer z z' p‖ * ∏ l, f l ≤ _
  by_cases hp : bothZero p
  · rw [if_pos hp]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [prod_const,card_univ] using hb univ
  rw [if_neg hp,zero_mul,zero_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [le_div_iff₀ (by positivity),mul_comm]
  obtain ⟨l,hl⟩ := separated_coord S x x' h hF p hp
  have h₀ := mul_le_mul hl (hb (univ.erase l)) (prod_nonneg fun i _ => hf i)
    (Nat.cast_nonneg S.P)
  change (S.F:ℝ)^2 * f l * ∏ i ∈ univ.erase l, f i ≤ _ at h₀
  rw [mul_assoc,mul_prod_erase _ _ (mem_univ l),
    mul_prod_erase _ (fun _ => (S.P:ℝ)) (mem_univ l),prod_const,card_univ] at h₀
  exact h₀

theorem rowWeight_bound (h : Separated S x x') (hF : S.F^4 ≤ S.P) :
    ∑ y, rowWeight S x x' z z' y ≤
      (S.P:ℝ)^Fintype.card σ * (2*weight^2/(S.F:ℝ)^2) := by
  have hn : 0 ≤ ∑ y, rowWeight S x x' z z' y :=
    sum_nonneg fun _ _ => rowWeight_nonneg _ _ _ _ _ _
  rw [← Complex.norm_of_nonneg hn,rowWeight_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun p _ => direction_sum S x x' z z' h hF p)).trans_eq
  rw [sum_add_distrib,← sum_mul,← sum_mul,outer_diag S.fpos,outer_mass S.fpos]
  ring

def rowTest : Test.{u,u} σ := interpolate (rowWeight S x x' z z')

theorem rowTest_mean (h : Separated S x x') (hF : S.F^4 ≤ S.P) :
    ‖(rowTest S x x' z z').mean‖ ≤
      2*weight^(Fintype.card σ+2)/(S.F:ℝ)^2 := by
  have hP : 0 < (S.P:ℝ) := by exact_mod_cast S.ppos
  have hw := weight_pos
  have hn : 0 ≤ ∑ y, rowWeight S x x' z z' y :=
    sum_nonneg fun _ _ => rowWeight_nonneg _ _ _ _ _ _
  rw [rowTest,interpolate_mean _ S.ppos,Complex.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_right (rowWeight_bound S x x' z z' h hF) (by positivity :
    0 ≤ (weight / S.P)^Fintype.card σ)).trans_eq
  rw [mul_right_comm,← mul_pow,mul_div_cancel₀ _ hP.ne',pow_add]
  ring

theorem rowTest_mass {m : ℕ} (hm : S.P ≤ 2^m) :
    (rowTest S x x' z z').mass ≤
      weight^2 * (6*weight*((m:ℝ)+2)) ^ Fintype.card σ := by
  rw [← outer_mass S.fpos z z']
  exact interpolate_mass _ S.ppos hm (outer z z') (direction S x x')
    (rowWeight_expand S x x' z z')

#print axioms rowWeight_expand
#print axioms rowWeight_bound
#print axioms rowTest_mean
#print axioms rowTest_mass

end
end MatrixLabel.Fourier
