import MatrixLabelFrequency
import MatrixLabelScaleBuild
import MatrixLabelControl
import MatrixProbSelect

/-!
# Simultaneous matrix labels for a finite experiment

The large-scale cutoff is chosen before the horizon. Every sufficiently
large m has the common matrix estimates up to that horizon. This combines
the finite rank and Fourier failure estimates on the same uniform grid.
It also verifies that the whole repetition band is among the indices with
uniform prescribed-vector atom bounds.
-/

set_option autoImplicit false

universe u v
namespace MatrixLabel
open Finset MatrixProb MatrixFreq Real
open scoped Classical
noncomputable section

variable {s m j L : ℕ} {c ρ C : ℝ} {G : Schedule s c}

theorem smooth_late (G : Schedule s c) (h : Plan s c ρ C) (hc : c ≤ 1/1000) :
    ∃ start : ℕ, ∀ m ≥ start, minWindow ≤ m ∧ Ready G ρ C m ∧ Smooth s c m := by
  obtain ⟨b,hb⟩ := ready_late G h
  let n := max (128+s+s*s) ⌈2*margin s⌉₊
  refine ⟨max minWindow (max b (n^4)),?_⟩
  intro m hm
  obtain ⟨hw,hm⟩ := max_le_iff.mp hm
  obtain ⟨hm,h₁⟩ := max_le_iff.mp hm
  have hn : n ≤ fourthCap m :=
    (le_fourthCap (Nat.cast_nonneg _)).mpr (by exact_mod_cast h₁)
  have ht := max_le_iff.mp hn
  exact ⟨hw,hb m hm,⟨by have := h.side; omega,h.nonneg,hc,ht.1,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht.2),(hb m hm).exp⟩⟩

private theorem rank_mass (h : Ready G ρ C m) (hs : Smooth s c m) :
    100*(s:ℝ)*fourthCap m < c*ρ*slack m := by
  let n : ℝ := fourthCap m
  have hn : (s:ℝ) ≤ n := by
    unfold n
    exact_mod_cast (show s ≤ fourthCap m by have := hs.rich; omega)

  have hp : 0 < (s:ℝ) := by exact_mod_cast hs.side
  have hpn := hp.trans_le hn
  have h₁ : 100 < s*(c*ρ) := lt_of_lt_of_le (by norm_num) h.size
  have h₂ : 100*(s:ℝ) < c*ρ*(s:ℝ)^2 := by
    linarith [mul_lt_mul_of_pos_right h₁ hp]
  have hr := mul_nonneg h.nonneg h.positive.le
  have h₃ := h₂.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le hn 2) hr)
  calc
    _ < c*ρ*n^2*n := mul_lt_mul_of_pos_right h₃ hpn
    _ = c*ρ*n^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cap_slack m) hr

private theorem band_root (h : Ready G ρ C m) (hj : j ∈ roots ρ m) :
    ρ*slack m ≤ 4*(j:ℝ)^3 := by
  have hm : 0 < m := by have := h.large; omega
  have hm' : (0:ℝ) < m := by positivity
  have hu := roots_bound h.positive.le h.unit hj
  have hj' : (j:ℝ) ≤ (m:ℝ)^(1/4:ℝ) := by
    apply (Nat.le_floor_iff (by positivity)).mp
    exact (le_fourthCap hm'.le).mpr (by exact_mod_cast hu)
  have hh : (j:ℝ)*slack m ≤ m := by
    apply (mul_le_mul_of_nonneg_right hj' (slack_nonneg m)).trans_eq
    rw [slack,← rpow_add hm',show (1/4:ℝ)+3/4 = 1 by norm_num,rpow_one]
  have hl := ((roots_mem h.positive.le).mp hj).1
  apply le_of_mul_le_mul_right _ hm'
  linarith [mul_le_mul_of_nonneg_right hl.le (slack_nonneg m),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (j:ℝ)^3)]

private theorem band_q (h : Ready G ρ C m) (hs : Smooth s c m) (hj : j ∈ roots ρ m) :
    m^100 < (G.scale j).Q := by
  have hm : 0 < m := by have := h.large; omega
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs.side
  have hfront := h.first.trans (mem_Ioc.mp hj).1.le
  have h₁ : 100*logb 2 (m:ℝ) < 4*c*(j:ℝ)^3/s := by
    rw [lt_div_iff₀ hp]
    have hh := rank_mass h hs
    have hl := mul_le_mul_of_nonneg_left (band_root h hj) h.nonneg
    linarith [mul_le_mul_of_nonneg_left hs.log_le hp.le]
  have h₂ : (m:ℝ)^100 < (2:ℝ)^(4*c*(j:ℝ)^3/s) := by
    apply (logb_lt_logb_iff (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [logb_pow,logb_rpow (by norm_num) (by norm_num)]
    exact_mod_cast h₁
  exact_mod_cast h₂.trans_le (G.interval j hfront).1

theorem band_active (h : Ready G ρ C m) (hs : Smooth s c m)
    (hL : 0 < L) (hm : m < L) :
    ∀ i ∈ band hL ρ m, i.val ∈ G.active m := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := (band_mem hL).mp hi
  have hu := roots_bound h.positive.le h.unit hj
  rw [index_val hL (hu.trans_lt hm)]
  refine mem_image.mpr ⟨j,G.active_iff.mpr ⟨h.first.trans (mem_Ioc.mp hj).1.le,hu,?_,
    band_q h hs hj⟩,rfl⟩
  have ht := ((roots_mem h.positive.le).mp hj).2
  rw [Nat.cast_pow]
  linarith [hs.cut_le,mul_le_of_le_one_left (Nat.cast_nonneg m) h.unit]

variable {σ : Type u} [Fintype σ]

/-- One frequency array works for all windows of a prescribed finite horizon. -/
theorem matrix_selection (G : Schedule s c) (hσ : Fintype.card σ = s)
    (hc : c ≤ 1/1000) (hp : ∀ C, 1 ≤ C → Plan s c ρ C) :
    ∃ (start : ℕ) (C K : ℝ), 1 ≤ C ∧ 0 ≤ K ∧ Supplied.{u,v} G σ ρ start C K := by
  have h := hp _ (atom_one s)
  obtain ⟨start,hstart⟩ := smooth_late G h hc
  refine ⟨start,atomConstant s,freqError s c,atom_one s,error_nonneg s h.nonneg,?_⟩
  intro L N hL hN
  let J := Ico start L
  have hw (m : ℕ) (hm : m ∈ J) : minWindow ≤ m ∧ m < L :=
    ⟨(hstart _ (mem_Ico.mp hm).1).1,(mem_Ico.mp hm).2⟩
  have hr (m : ℕ) (hm : m ∈ J) : Ready G ρ (atomConstant s) m :=
    (hstart _ (mem_Ico.mp hm).1).2.1
  have hs (m : ℕ) (hm : m ∈ J) : Smooth s c m :=
    (hstart _ (mem_Ico.mp hm).1).2.2
  obtain ⟨ω,hω⟩ := MatrixProb.select G (G.catalog σ) J G.active modulusCap
    hL hσ hN hw hr (fun _ hm => G.valid (hs _ hm) hσ)
  refine ⟨ω,?_⟩
  intro m hm hlt
  have hj : m ∈ J := mem_Ico.mpr ⟨hm,hlt⟩
  obtain ⟨hout,hg⟩ := hω _ hj
  exact ⟨hr _ hj,hout,
    ⟨G.active m,band_active (hr _ hj) (hs _ hj) hL hlt,
      G.atoms hL ω (hs _ hj) hσ hlt hg⟩,
    G.pair_frequency hL ω (hs _ hj) hσ hlt hg,
    G.single_frequency hL ω (hs _ hj) hσ hlt hg⟩

/-- Construction including the common schedule, before choosing the horizon. -/
theorem matrix_labels (hσ : Fintype.card σ = s) (hc₀ : 0 < c) (hc : c ≤ 1/1000)
    (hp : ∀ C, 1 ≤ C → Plan s c ρ C) :
    ∃ (G : Schedule s c) (start : ℕ) (C K : ℝ),
      1 ≤ C ∧ 0 ≤ K ∧ Supplied.{u,v} G σ ρ start C K := by
  have hs : 0 < s := by have := (hp 1 le_rfl).side; omega
  obtain ⟨G⟩ := schedule_exists hs hc₀
  exact ⟨G,matrix_selection G hσ hc hp⟩

#print axioms band_active
#print axioms matrix_selection
#print axioms matrix_labels

end
end MatrixLabel
