import MatrixFreqExpand
import MatrixFreqScalar

/-!
# Scalar frequencies of the modes in a suffix product

The first active scale supplies a nonzero slope, bounded below by
1 / (2^l Q_l). Replacing one frequency index at this scale therefore
gives a scalar arithmetic grid. The upper bound for every slope also
controls the total frequency when the scale is large.
-/

set_option autoImplicit false

universe u v w
namespace MatrixFreq
noncomputable section
open Finset MatrixLabel

theorem suffix_subset (S : Finset ℕ) (l : ℕ) : suffix S l ⊆ S := filter_subset _ _

theorem mem_suffix_self {S : Finset ℕ} {l : ℕ} (hl : l ∈ S) : l ∈ suffix S l :=
  mem_filter.mpr ⟨hl,le_rfl⟩

namespace Catalog

variable {κ : Type v} (C : Catalog.{u,v,w} κ) {S T : Finset ℕ} {l m U N D : ℕ}

def slope (c : C.Pick T) (a : C.Mode c) (j : T) (i : κ) : ℝ :=
  (C.hz c a j i : ℝ) / ((2:ℝ)^j.val * C.R j.val i)

def width (l : ℕ) : ℝ := (2:ℝ)^l * C.Q l

variable [Fintype κ] {ι : Type*}

theorem width_pos (h : C.Valid S m U) (hl : l ∈ S) : 0 < C.width l := by
  have := h.qpos l hl
  unfold width
  positivity

theorem slope_small (h : C.Valid S m U) (ht : T ⊆ S) (c : C.Pick T) (a : C.Mode c)
    (j : T) (i : κ) : |C.slope c a j i| ≤ 1 / (2:ℝ)^j.val := by
  have hj := ht j.property
  have hp : 0 < (C.R j.val i:ℝ) := by exact_mod_cast (h.resolution _ hj i).1
  have hb : |(C.hz c a j i:ℝ)| ≤ C.R j.val i := by
    unfold hz
    exact_mod_cast (h.degree _ hj (c j) (a j) i).le
  rw [slope,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^j.val * C.R j.val i)]
  calc
    _ ≤ (C.R j.val i:ℝ) / ((2:ℝ)^j.val * C.R j.val i) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

theorem slope_big (h : C.Valid S m U) (ht : T ⊆ S) (c : C.Pick T) (a : C.Mode c)
    (j : T) (i : κ) (ha : C.hz c a j i ≠ 0) :
    1 ≤ |C.slope c a j i| * C.width j.val := by
  have hj := ht j.property
  have hp : 0 < (C.R j.val i:ℝ) := by exact_mod_cast (h.resolution _ hj i).1
  have hb : (1:ℝ) ≤ |(C.hz c a j i:ℝ)| := by
    have h₀ : 0 < |C.hz c a j i| := abs_pos.mpr ha
    exact_mod_cast (show (1:ℤ) ≤ |C.hz c a j i| by omega)
  rw [slope,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^j.val * C.R j.val i)]
  have hw : (2:ℝ)^j.val * C.R j.val i ≤ C.width j.val :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (h.resolution _ hj i).2) (by positivity)
  calc
    _ ≤ |(C.hz c a j i:ℝ)| := hb
    _ = |(C.hz c a j i:ℝ)| / ((2:ℝ)^j.val * C.R j.val i) * ((2:ℝ)^j.val * C.R j.val i) :=
      (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

theorem pulse_eq (c : C.Pick T) (a : C.Mode c) (idx : ℕ → ι) (z : Space ι κ N) :
    C.pulse c a idx z =
      ∑ j : T, ∑ i, ((z (idx j.val) i).val:ℝ)/N * C.slope c a j i := by
  unfold pulse theta slope
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem pulse_bound (h : C.Valid S m U) (ht : T ⊆ S) (c : C.Pick T) (a : C.Mode c)
    (idx : ℕ → ι) (z : Space ι κ N) :
    |C.pulse c a idx z| ≤ ∑ j ∈ T, (Fintype.card κ:ℝ) / (2:ℝ)^j := by
  rw [pulse_eq]
  calc
    _ ≤ ∑ j : T, ∑ i, |((z (idx j.val) i).val:ℝ)/N * C.slope c a j i| := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : T, ∑ _i : κ, 1 / (2:ℝ)^j.val := by
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (grid_unit _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (grid_unit _).2).trans
        (C.slope_small h ht c a j i)
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact sum_attach T (fun j => (Fintype.card κ:ℝ) / (2:ℝ)^j)

variable [DecidableEq ι] [DecidableEq κ]

theorem pulse_affine (c : C.Pick T) (a : C.Mode c) (idx : ℕ → ι)
    (hi : Set.InjOn idx ↑T) (p : T) (q : κ) (z : Space ι κ N) :
    ∃ u, ∀ k : Fin N, C.pulse c a idx (renew (idx p.val) q z k) =
      grid u (C.slope c a p q) k := by
  let g (j : T) (i : κ) := ((z (idx j.val) i).val:ℝ)/N * C.slope c a j i
  refine ⟨(∑ j ∈ univ.erase p, ∑ i, g j i) + ∑ i ∈ univ.erase q, g p i, ?_⟩
  intro k
  rw [pulse_eq, ← sum_erase_add _ _ (mem_univ p),grid,add_assoc]
  congr 1
  · refine sum_congr rfl fun j hj => sum_congr rfl fun i _ => ?_
    have h : idx j.val ≠ idx p.val := fun he =>
      (mem_erase.mp hj).1 (Subtype.ext (hi j.property p.property he))
    simp only [g,renew,h,false_and,if_false]
  · rw [← sum_erase_add _ _ (mem_univ q),renew_self]
    congr 1
    refine sum_congr rfl fun i hi' => ?_
    simp only [g,renew,(mem_erase.mp hi').1,and_false,if_false]

variable [Fintype ι]

theorem mode_bound (h : C.Valid S m U) (hl : l ∈ S)
    (c : C.Pick (suffix S l)) (a : C.Mode c) (ha : C.coeff c l a ≠ 0)
    (idx : ℕ → ι) (hi : Set.InjOn idx ↑S) (hD : 0 < D) (hN : (2:ℕ)^m ≤ N) :
    (∑ z : Space ι κ N, envelope m D (C.pulse c a idx z)) ≤
      bound m D (C.width l) * Fintype.card (Space ι κ N) := by
  obtain ⟨q,hq⟩ := C.active (mem_suffix_self hl) ha
  let p : suffix S l := ⟨l,mem_suffix_self hl⟩
  have ht := suffix_subset S l
  have hi' : Set.InjOn idx ↑(suffix S l) := hi.mono ht
  have hs : 1 / (2:ℝ)^p.val ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  exact envelope_total (idx l) q (C.pulse c a idx) hD hN
    ((C.slope_small h ht c a p q).trans hs)
    (C.width_pos h hl) (C.slope_big h ht c a p q hq) (C.pulse_affine c a idx hi' p q)

#print axioms pulse_bound
#print axioms pulse_affine
#print axioms mode_bound

end Catalog
end
end MatrixFreq