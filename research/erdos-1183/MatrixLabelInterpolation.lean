import MatrixLabelTest
import MatrixLabelFejer
import Mathlib.Data.Int.Interval
import Mathlib.Data.Complex.BigOperators

/-!
# Products of tests on separate coordinates

Spatial blocks are indexed independently in the Fourier expansion. The
constant coefficient of their product is the product of their constant
coefficients, even with multiple representations of the zero frequency.
The unmerged absolute coefficient sum is also exactly multiplicative.
-/

set_option autoImplicit false

universe u
namespace MatrixLabel
open MatrixFreq Finset
noncomputable section

theorem prod_silent {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (c : ι → ℂ) :
    (if ∀ i, p i then ∏ i, c i else 0) = ∏ i, if p i then c i else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

namespace Test
variable {ι κ τ : Type u}

/-- A test for an omitted scale. -/
def unity (κ : Type u) : Test.{u,u} κ where
  Term := ULift.{u} Unit
  finite := inferInstance
  coeff _ := 1
  freq _ _ := 0

@[simp] theorem unity_mass : (unity κ).mass = 1 := by simp [mass,unity]

theorem unity_degree {R : κ → ℕ} (h : ∀ i, 0 < R i) : (unity κ).Degree R := by
  intro a i
  simpa only [unity,abs_zero,Int.natCast_pos] using h i

@[simp] theorem unity_value [Fintype κ] (θ : κ → ℝ) : (unity κ).value θ = 1 := by
  simp [value,unity]

@[simp] theorem unity_mean [Fintype κ] : (unity κ).mean = 1 := by simp [mean,unity]

/-- Combine two tests on disjoint blocks of variables. -/
def direct (A : Test.{u,u} κ) (B : Test.{u,u} τ) : Test.{u,u} (κ ⊕ τ) where
  Term := A.Term × B.Term
  finite := inferInstance
  coeff t := A.coeff t.1 * B.coeff t.2
  freq t := Sum.elim (A.freq t.1) (B.freq t.2)

variable (A : Test.{u,u} κ) (B : Test.{u,u} τ)

theorem direct_mass : (A.direct B).mass = A.mass * B.mass := by
  simp only [mass,direct,Fintype.sum_prod_type,norm_mul,sum_mul_sum]

theorem direct_degree {R : κ → ℕ} {S : τ → ℕ} (hA : A.Degree R) (hB : B.Degree S) :
    (A.direct B).Degree (Sum.elim R S) := by
  intro t i
  cases i with
  | inl i => exact hA t.1 i
  | inr i => exact hB t.2 i

theorem direct_value [Fintype κ] [Fintype τ] (θ : κ ⊕ τ → ℝ) :
    (A.direct B).value θ =
      A.value (fun i => θ (.inl i)) * B.value (fun j => θ (.inr j)) := by
  simp only [value,direct,Fintype.sum_prod_type,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,sum_mul_sum,chi_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem direct_mean [Fintype κ] [Fintype τ] : (A.direct B).mean = A.mean * B.mean := by
  simp only [mean,direct,Fintype.sum_prod_type,sum_mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases ha : ∀ i, A.freq a i = 0 <;> by_cases hb : ∀ i, B.freq b i = 0 <;>
    simp [ha,hb]

variable [Fintype ι] [DecidableEq ι] (T : ι → Test.{u,u} κ)

/-- A product across a finite family of coordinate blocks. -/
def blocks : Test.{u,u} (ι × κ) where
  Term := ∀ i, (T i).Term
  finite := inferInstance
  coeff a := ∏ i, (T i).coeff (a i)
  freq a p := (T p.1).freq (a p.1) p.2

theorem blocks_mass : (blocks T).mass = ∏ i, (T i).mass := by
  simp only [mass,blocks,norm_prod]
  exact (Fintype.prod_sum (fun i (a : (T i).Term) => ‖(T i).coeff a‖)).symm

theorem blocks_degree {R : ι → κ → ℕ} (h : ∀ i, (T i).Degree (R i)) :
    (blocks T).Degree (fun p => R p.1 p.2) :=
  fun a p => h p.1 (a p.1) p.2

variable [Fintype κ]

theorem blocks_value (θ : ι × κ → ℝ) :
    (blocks T).value θ = ∏ i, (T i).value (fun j => θ (i,j)) := by
  unfold value
  rw [Fintype.prod_sum]
  simp only [blocks,Fintype.sum_prod_type,chi_sum,prod_mul_distrib]

theorem blocks_mean : (blocks T).mean = ∏ i, (T i).mean := by
  unfold mean
  rw [Fintype.prod_sum]
  simp only [blocks]
  apply sum_congr rfl
  intro t _
  have h : (∀ p : ι × κ, (T p.1).freq (t p.1) p.2 = 0) ↔
      ∀ i j, (T i).freq (t i) j = 0 :=
    ⟨fun h i j => h (i,j),fun h p => h p.1 p.2⟩
  simp only [h]
  exact prod_silent _ _

#print axioms direct_value
#print axioms blocks_value
#print axioms blocks_mean
#print axioms blocks_mass

end Test
end
end MatrixLabel

/-!
# Absolute coefficient sum of one interpolated coordinate

The translated P-grid is injected into signed distance bins by taking
the ordinary floor of P times a centered representative. The trivial and
geometric bounds for the Dirichlet sum then give a harmonic majorant.
The resulting logarithmic price holds uniformly for every real translate.
-/

set_option autoImplicit false

namespace MatrixLabel.Fourier
open Finset MatrixFreq
noncomputable section

private theorem harmonic_dyadic (m : ℕ) :
    (∑ i ∈ range (2^m), 1 / ((i:ℝ)+1)) ≤ 1 + (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add]
    have h : (∑ i ∈ range (2^m), 1 / (((2^m+i:ℕ):ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ range (2^m), 1 / ((2^m:ℕ):ℝ) := by
          apply sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith [show 0 ≤ (i:ℝ) by positivity]
        _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
    push_cast
    push_cast at h
    linarith

private theorem harmonic {P m : ℕ} (hm : P ≤ 2^m) :
    (∑ i ∈ range (P+1), 1 / ((i:ℝ)+1)) ≤ (m:ℝ)+2 := by
  have h : P+1 ≤ 2^(m+1) := by
    have hp : 0 < (2:ℕ)^m := by positivity
    rw [pow_succ]
    omega
  have he : 1 + ((m+1 : ℕ):ℝ) = (m : ℝ)+2 := by push_cast; ring
  exact (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => by positivity)).trans ((harmonic_dyadic (m+1)).trans_eq he)

/-- A signed harmonic majorant on the possible lifts. -/
private theorem signed_harmonic {P m : ℕ} (hm : P ≤ 2^m) :
    (∑ i ∈ Icc (-(P:ℤ)) (P:ℤ), 1 / ((i.natAbs : ℝ)+1)) ≤ 2*((m:ℝ)+2) := by
  let f (i : ℤ) := 1 / ((i.natAbs : ℝ)+1)
  let A := (range (P+1)).image (fun i : ℕ => (i:ℤ))
  let B := (range (P+1)).image (fun i : ℕ => -(i:ℤ))
  have hs : Icc (-(P:ℤ)) (P:ℤ) ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    by_cases h : 0 ≤ i
    · exact mem_union_left _ (mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(-i).toNat,mem_range.mpr (by omega),by omega⟩)
  have hA : ∑ i ∈ A, f i ≤ (m:ℝ)+2 := by
    unfold A
    rw [sum_image (by intro i _ j _ h; simpa using h)]
    simpa [f] using harmonic hm
  have hB : ∑ i ∈ B, f i ≤ (m:ℝ)+2 := by
    unfold B
    rw [sum_image (by intro i _ j _ h; simpa using h)]
    simpa [f] using harmonic hm
  change ∑ i ∈ Icc (-(P:ℤ)) (P:ℤ), f i ≤ _
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold f; positivity)).trans
  have hn : 0 ≤ ∑ i ∈ A ∩ B, f i := sum_nonneg fun _ _ => by unfold f; positivity
  have he : (∑ i ∈ A ∪ B, f i) + ∑ i ∈ A ∩ B, f i =
      (∑ i ∈ A, f i) + ∑ i ∈ B, f i := sum_union_inter
  linarith

variable {P m : ℕ}

/-- Translated integer lift of the centered distance bin. -/
def binIndex (P : ℕ) (t : ℝ) (i : Fin P) :=
  ⌊(P : ℝ) * centered (t - i.val / (P : ℝ))⌋

theorem binIndex_mem (t : ℝ) (i : Fin P) :
    binIndex P t i ∈ Icc (-(P:ℤ)) (P:ℤ) := by
  let x := t - i.val / (P : ℝ)
  have h : |(P : ℝ) * centered x| ≤ P := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg P : 0 ≤ (P : ℝ))]
    have hu : |centered x| ≤ 1 := (distZ_half x).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg P)).trans_eq (mul_one _)
  apply mem_Icc.mpr
  constructor
  · rw [binIndex,Int.le_floor,Int.cast_neg,Int.cast_natCast]
    exact (abs_le.mp h).1
  · rw [binIndex,Int.floor_le_iff,Int.cast_natCast]
    exact (abs_le.mp h).2.trans_lt (lt_add_one _)

theorem binIndex_injective (hP : 0 < P) (t : ℝ) : Function.Injective (binIndex P t) := by
  let q (i : Fin P) := ⌊t - i.val/(P:ℝ) + 1/2⌋
  have h (i : Fin P) : (⌊(P:ℝ)*t⌋ - binIndex P t i) % (P:ℤ) = (i.val:ℤ) := by
    have hp : (P : ℝ) ≠ 0 := by positivity
    have he : (P : ℝ) * centered (t - i.val/(P:ℝ)) =
        (P : ℝ)*t - ((i.val + P*q i : ℤ) : ℝ) := by
      unfold centered q
      push_cast
      rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp]
      ring
    rw [binIndex,he,Int.floor_sub_intCast,sub_sub_cancel,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  intro i j hij
  have hi := h i
  rw [hij,h j] at hi
  exact Fin.ext (by omega)

private theorem floor_natAbs_bound (x : ℝ) :
    (⌊x⌋.natAbs : ℝ) ≤ |x| + 1 := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x,
    le_abs_self x,neg_le_abs x]

private theorem harmonic_point (t : ℝ) (i : Fin P) :
    ‖dirichlet P (t - i.val/(P:ℝ))‖ ≤
      3*(P:ℝ) * (1 / (((binIndex P t i).natAbs:ℝ)+1)) := by
  let x := t - i.val/(P:ℝ)
  have he := floor_natAbs_bound ((P:ℝ)*centered x)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg P : 0 ≤ (P:ℝ))] at he
  have hu : (((binIndex P t i).natAbs:ℝ)+1) ≤ P*distZ x + 2 := by
    change ((⌊(P:ℝ)*centered x⌋.natAbs:ℝ)+1) ≤ P*|centered x| + 2
    linarith
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hd := mul_le_mul_of_nonneg_left (dirichlet_dist P x) (Nat.cast_nonneg P)
  apply le_trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  linarith [dirichlet_bound P x, show 0 ≤ (P:ℝ) by positivity]


theorem grid_dirichlet (hP : 0 < P) (hm : P ≤ 2^m) (t : ℝ) :
    ∑ i : Fin P, ‖dirichlet P (t-i.val/(P:ℝ))‖ ≤ 6*(P:ℝ)*((m:ℝ)+2) := by
  let f (j : ℤ) := 1 / ((j.natAbs : ℝ)+1)
  let A := univ.image (binIndex P t)
  have hs : A ⊆ Icc (-(P:ℤ)) (P:ℤ) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact binIndex_mem _ _
  have hu : ∑ j ∈ A, f j ≤ 2*((m:ℝ)+2) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold f; positivity)).trans
      (signed_harmonic hm)
  unfold A at hu
  rw [sum_image (binIndex_injective hP t).injOn] at hu
  apply (sum_le_sum (fun i _ => harmonic_point t i)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*(P:ℝ))).trans_eq (by ring)

theorem interpolation_mass (hP : 0 < P) (hm : P ≤ 2^m) (t : ℝ) :
    ∑ g : Pair P, amp P * ‖dirichlet P (t-(mode g:ℝ)/P)‖ ≤
      6*weight*((m:ℝ)+2) := by
  have h (j : Fin P) :
      ∑ i : Fin P, ‖dirichlet P (t-(mode (i,j):ℝ)/P)‖ ≤ 6*(P:ℝ)*((m:ℝ)+2) := by
    have e (i : Fin P) : t-(mode (i,j):ℝ)/P = t+j.val/(P:ℝ)-i.val/(P:ℝ) := by
      simp only [mode,Int.cast_sub,Int.cast_natCast]
      ring
    simp_rw [e]
    exact grid_dirichlet hP hm _
  rw [← mul_sum,Fintype.sum_prod_type_right]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h j) (amp_nonneg P)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,amp]
  field_simp

#print axioms grid_dirichlet
#print axioms interpolation_mass

end
end MatrixLabel.Fourier

/-!
# Rectangular Fejér tests

The test at resolution R factors over coordinates. Its value is a real
nonnegative product, at least one in the prescribed cells. Both the
translated half-open cells and nearest-centered cells allow a tie at
either closed endpoint in the majorant.
-/

set_option autoImplicit false

namespace MatrixLabel.Fourier
open MatrixFreq Finset
noncomputable section

variable {R : ℕ}

/-- A point covered by a cell centered at c in grid units, with any integer lift. -/
theorem cell_lift (hR : 0 < R) {x c : ℝ} (t : ℤ)
    (hx : |(R : ℝ) * x - c - (R:ℝ)*t| ≤ 1/2) : 1 ≤ kernel R (x-c/R) := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  apply kernel_close hR t
  have he : x - c/R - t = (R*x - c - (R:ℝ)*t)/R := by field_simp
  rw [he,abs_div,abs_of_pos hr,← div_div]
  exact div_le_div_of_nonneg_right hx hr.le

/-- Either cell-center convention is encoded by δ. For ordinary bins δ=1/2,
and for the nearest grid center δ=0. -/
theorem cell_kernel (hR : 0 < R) (x δ : ℝ) {a : ℤ}
    (ha : a = ⌊(R:ℝ)*x - δ + 1/2⌋ % (R:ℤ)) :
    1 ≤ kernel R (x - (a+δ)/R) := by
  let z := (R:ℝ)*x - δ + 1/2
  apply cell_lift hR (⌊z⌋ / (R:ℤ))
  have he : (a:ℝ) + R * (↑(⌊z⌋/(R:ℤ)):ℝ) = (⌊z⌋:ℝ) := by
    subst a
    exact_mod_cast Int.emod_add_mul_ediv ⌊z⌋ (R:ℤ)
  rw [abs_le]
  have hl := Int.floor_le z
  have hu := Int.lt_floor_add_one z
  dsimp only [z] at *
  constructor <;> linarith

theorem ordinary_cell (hR : 0 < R) (x : ℝ) {a : ℤ}
    (ha : a = ⌊(R:ℝ)*x⌋ % (R:ℤ)) :
    1 ≤ kernel R (x - ((a:ℝ)+1/2)/R) := by
  apply cell_kernel hR
  rwa [sub_add_cancel]

theorem nearest_cell (hR : 0 < R) (x : ℝ) {a : ℤ}
    (ha : a = ⌊(R:ℝ)*x+1/2⌋ % (R:ℤ)) :
    1 ≤ kernel R (x - (a:ℝ)/R) := by
  simpa only [add_zero] using cell_kernel hR x 0 (a := a) (by rwa [sub_zero])

variable {σ : Type u} [Fintype σ] [DecidableEq σ]

def box (R : ℕ) (c : σ → ℝ) : Test.{u,u} σ where
  Term := σ → Pair R
  finite := inferInstance
  coeff g := ∏ l, coef (c l) (g l)
  freq g l := mode (g l)

theorem box_degree (R : ℕ) (c : σ → ℝ) :
    (box R c).Degree (fun _ => R) := fun a i => mode_lt (a i)

theorem box_mass (hR : 0 < R) (c : σ → ℝ) :
    (box R c).mass = weight ^ Fintype.card σ := by
  have he : ∏ l, ∑ p : Pair R, ‖coef (c l) p‖ = weight ^ Fintype.card σ := by
    simp only [coef_mass hR,prod_const,card_univ]
  rw [Fintype.prod_sum] at he
  simpa only [Test.mass,box,norm_prod] using he

theorem box_value (R : ℕ) (c θ : σ → ℝ) :
    (box R c).value θ = ((∏ l, kernel R (θ l - c l) : ℝ) : ℂ) := by
  simp only [Test.value,box,Complex.ofReal_prod,kernel_expand,Fintype.prod_sum,
    chi_sum,prod_mul_distrib]

theorem box_mean (hR : 0 < R) (c : σ → ℝ) :
    (box R c).mean = ((weight / R : ℝ) : ℂ) ^ Fintype.card σ := by
  have he : (∏ l, ∑ p : Pair R, if mode p = 0 then coef (c l) p else 0) =
      ((weight / R : ℝ) : ℂ) ^ Fintype.card σ := by
    simp only [coef_mean hR,prod_const,card_univ]
  rw [Fintype.prod_sum] at he
  unfold Test.mean
  apply Eq.trans _ he
  apply sum_congr rfl
  intro g _
  exact prod_silent (fun l => mode (g l) = 0) (fun l => coef (c l) (g l))

#print axioms box_value
#print axioms box_mass
#print axioms box_mean

end
end MatrixLabel.Fourier

/-!
# Interpolation of a nonnegative function on the finite row grid

A sum of translates of a rectangular kernel dominates the function at
each containing cell. Grouping all translates with the same ordered pairs
of indices before taking absolute values gives a logarithmic price per
coordinate for each character of the grid function.
-/

set_option autoImplicit false

namespace MatrixLabel.Fourier
open MatrixFreq Finset
noncomputable section

variable {P m : ℕ} {σ : Type u} [Fintype σ] [DecidableEq σ]

theorem prod_at_least_one {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i, f i := by
  simpa only [prod_const_one] using
    (prod_le_prod (fun _ _ => zero_le_one) (fun i _ => hf i) :
      ∏ _ : ι, (1:ℝ) ≤ ∏ i, f i)

def center (y : σ → Fin P) (l : σ) : ℝ := (((y l).val:ℝ) + 1/2) / P

def interpolate (G : (σ → Fin P) → ℝ) : Test.{u,u} σ where
  Term := σ → Pair P
  finite := inferInstance
  coeff g := ∑ y, (G y : ℂ) * (box P (center y)).coeff g
  freq g l := mode (g l)

def interpolant (G : (σ → Fin P) → ℝ) (θ : σ → ℝ) : ℝ :=
  ∑ y, G y * ∏ l, kernel P (θ l - center y l)

variable (G : (σ → Fin P) → ℝ)

theorem interpolate_degree : (interpolate G).Degree (fun _ => P) :=
  fun g i => mode_lt (g i)

theorem interpolate_value (θ : σ → ℝ) :
    (interpolate G).value θ = (interpolant G θ : ℂ) := by
  have h : (interpolant G θ : ℂ) = ∑ y, (G y : ℂ) * (box P (center y)).value θ := by
    simp only [interpolant,Complex.ofReal_sum,Complex.ofReal_mul,box_value]
  rw [h]
  simp only [Test.value,interpolate,box,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun g _ => mul_assoc _ _ _

theorem interpolant_nonneg (hG : ∀ y, 0 ≤ G y) (θ : σ → ℝ) :
    0 ≤ interpolant G θ :=
  sum_nonneg fun y _ => mul_nonneg (hG y) (prod_nonneg fun _ _ => kernel_nonneg _ _)

theorem interpolant_lower (hP : 0 < P) (hG : ∀ y, 0 ≤ G y) (θ : σ → ℝ)
    (y : σ → Fin P) (hy : ∀ l, ((y l).val:ℤ) = ⌊(P:ℝ)*θ l⌋ % (P:ℤ)) :
    G y ≤ interpolant G θ := by
  have h : 1 ≤ ∏ l, kernel P (θ l - center y l) := by
    apply prod_at_least_one
    intro l
    simpa only [center,Int.cast_natCast] using ordinary_cell hP (θ l) (hy l)
  let f (j : σ → Fin P) := G j * ∏ l, kernel P (θ l - center j l)
  have hf (j) (_ : j ∈ univ) : 0 ≤ f j :=
    mul_nonneg (hG j) (prod_nonneg fun l _ => kernel_nonneg P (θ l - center j l))
  have hu : f y ≤ ∑ j, f j := single_le_sum (f:=f) hf (mem_univ y)
  exact (le_mul_of_one_le_right (hG y) h).trans hu

theorem interpolate_mean (hP : 0 < P) :
    (interpolate G).mean =
      (((∑ y, G y) * (weight / P) ^ Fintype.card σ : ℝ) : ℂ) := by
  have he : (((∑ y, G y) * (weight / P) ^ Fintype.card σ : ℝ) : ℂ) =
      ∑ y, (G y : ℂ) * (box P (center y)).mean := by
    simp only [box_mean hP,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum,sum_mul]
  rw [he]
  simp only [Test.mean,interpolate,box,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  by_cases h : ∀ l, mode (g l) = 0 <;> simp [h]

def wave (y : σ → Fin P) (v : σ → ℝ) : ℂ :=
  chi (∑ l, (y l).val * v l)

/-- Translate of an individual row character, with all cells already combined. -/
def translate (v : σ → ℝ) (g : σ → Pair P) : ℂ :=
  ∑ y : σ → Fin P, wave y v * (box P (center y)).coeff g

private theorem translate_term (v : ℝ) (g : Pair P) (i : Fin P) :
    chi (i.val * v) * coef (((i.val:ℝ) + 1/2) / P) g =
      coef ((1/2:ℝ) / P) g * chi (i.val * (v-(mode g:ℝ)/P)) := by
  rw [coef,coef,mul_left_comm,← chi_add,mul_assoc,← chi_add]
  congr 2
  ring

theorem translate_formula (v : σ → ℝ) (g : σ → Pair P) :
    translate v g = ∏ l, coef ((1/2:ℝ) / P) (g l) *
      dirichlet P (v l - (mode (g l):ℝ) / P) := by
  simp only [translate,wave,box,center,chi_sum,dirichlet_fin,mul_sum,Fintype.prod_sum]
  exact sum_congr rfl fun y _ => by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun l _ => translate_term _ _ _

theorem translate_bound (hP : 0 < P) (hm : P ≤ 2^m) (v : σ → ℝ) :
    ∑ g : σ → Pair P, ‖translate v g‖ ≤
      (6*weight*((m:ℝ)+2)) ^ Fintype.card σ := by
  have h : (∏ l, ∑ j : Pair P, amp P *
      ‖dirichlet P (v l-(mode j:ℝ)/P)‖) ≤ ∏ _ : σ, 6*weight*((m:ℝ)+2) :=
    prod_le_prod
      (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (amp_nonneg P) (norm_nonneg _))
      (fun l _ => interpolation_mass hP hm (v l))
  rw [Fintype.prod_sum,prod_const,card_univ] at h
  simpa only [translate_formula,norm_prod,norm_mul,coef_norm] using h

theorem interpolate_mass (hP : 0 < P) (hm : P ≤ 2^m)
    {ι : Type*} [Fintype ι] (a : ι → ℂ) (v : ι → σ → ℝ)
    (he : ∀ y, (G y : ℂ) = ∑ i, a i * wave y (v i)) :
    (interpolate G).mass ≤ (∑ i, ‖a i‖) *
      (6*weight*((m:ℝ)+2)) ^ Fintype.card σ := by
  have h (g : σ → Pair P) : (interpolate G).coeff g =
      ∑ i, a i * translate (v i) g := by
    simp only [interpolate,translate,he,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  unfold Test.mass
  simp_rw [h]
  apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro i _
  simp only [norm_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (translate_bound hP hm (v i)) (norm_nonneg _)

#print axioms interpolant_lower
#print axioms interpolate_mean
#print axioms interpolate_mass

end
end MatrixLabel.Fourier
