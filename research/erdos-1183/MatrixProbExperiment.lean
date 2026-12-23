import MatrixProbActual
import MatrixProbBudget
import MatrixLabelDyadic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The matrix rank event for dyadic steps

The experiment uses a single finite draw for both x coordinates and the
matrix entries. The failed event is small simultaneously over all step
sizes in the dyadic interval and all gaps up to m². Outside that event
each step and gap has a single set of good indices and a list of allowed
vectors at each retained index. Those lists work for every start, with
no extra union bound in the start position.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb

variable {ι σ : Type*} {m d r N : ℕ}

def tests (m : ℕ) := Ioc (2^(m-1)) (2^m) ×ˢ Icc 1 (m^2)

theorem tests_card (m : ℕ) : (tests m).card ≤ 2^m*m^2 := by
  rw [tests,card_product,Nat.card_Ioc,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem test_mem : (d,r) ∈ tests m ↔
    (2^(m-1) < d ∧ d ≤ 2^m) ∧ (1 ≤ r ∧ r ≤ m^2) := by
  simp only [tests,mem_product,mem_Ioc,mem_Icc]

/-- Unrounded displacement in units of grid spacing. -/
def displacement (L : ι → ℕ) (v : ℕ × ℕ) (i : ι) : ℝ :=
  v.2 * ((v.1:ℝ) / 2^(L i))

theorem range_disp (L : ι → ℕ) (i : ι) {v : ℕ × ℕ} {P : ℕ} (hv : v ∈ tests m)
    (hl : P*2^(L i) ≤ 2^(m-1)) (hn : 2^m*m^2 ≤ N) :
    (P:ℝ) ≤ displacement L v i ∧ displacement L v i ≤ N := by
  obtain ⟨⟨hd,hd'⟩,hr,hr'⟩ := (test_mem (d:=v.1) (r:=v.2)).mp hv
  have hh : P*2^(L i) ≤ v.1 := hl.trans hd.le
  have hr1 : (1:ℝ) ≤ v.2 := by exact_mod_cast hr
  have hup : v.2*v.1 ≤ N := by rw [mul_comm]; exact (Nat.mul_le_mul hd' hr').trans hn
  constructor
  · have hl' : (P:ℝ) ≤ (v.1:ℝ) / 2^(L i) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hh
    exact hl'.trans (le_mul_of_one_le_left (by positivity) hr1)
  · unfold displacement
    have h2 : (1:ℝ) ≤ 2^(L i) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (v.2:ℝ) * v.1 := mul_le_mul_of_nonneg_left
        (div_le_self (Nat.cast_nonneg _) h2) (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast hup

/-- The same normalized frequencies are used for every base point. -/
def sample (L : ι → ℕ) (ω : ι → Draw σ (Fin N)) (n d : ℝ) (i : ι) : Sample σ where
  grid := Grid.actual n d (L i)
  xi j := ((ω i (.inl j)).val : ℝ) / N
  zeta j l := ((ω i (.inr (j,l))).val : ℝ) / N

theorem sample_valid (L : ι → ℕ) (ω : ι → Draw σ (Fin N)) (n d : ℝ) (i : ι) :
    (sample L ω n d i).Valid := by
  have hu (x : Fin N) : |(x.val:ℝ)/N| ≤ 1 := by
    rw [abs_of_nonneg (MatrixFreq.grid_unit x).1]
    exact (MatrixFreq.grid_unit x).2
  exact ⟨fun j => hu _,fun j l => hu _⟩

variable (S : ι → Scale) (L : ι → ℕ)

def binMatrix (ω : ι → Draw σ (Fin N)) (d r : ℕ) (i : ι) :=
  fromDraw (gridBin (S i).P (displacement L (d,r) i)) (ω i)

theorem matrix_eq (ω : ι → Draw σ (Fin N)) (n : ℝ) (d r : ℕ) (i : ι) :
    matrix (sample L ω n d i) (S i) (r:ℤ) = binMatrix S L ω d r i := by
  funext j l
  simp only [matrix,sample,Grid.actual,Int.cast_natCast,binMatrix,fromDraw,gridBin,displacement]

variable [Fintype σ]

/-- The vector lists are fixed before choosing a base point. -/
def listAt (ω : ι → Draw σ (Fin N)) (d r : ℕ) (i : ι) :=
  allowed (S i) (binMatrix S L ω d r i)

theorem repeat_at (ω : ι → Draw σ (Fin N)) (n : ℝ) (i : ι) {a b : ℤ} (hr : b-a = r)
    (he : (sample L ω n d i).letter (S i) a = (sample L ω n d i).letter (S i) b) :
    (sample L ω n d i).x (S i) a ∈ listAt S L ω d r i := by
  have h := agreement _ _ (sample_valid _ _ _ _ _) he
  rw [hr,matrix_eq] at h
  exact h

variable [Fintype ι] [∀ i, Fact (S i).Q.Prime]

def exceptional (B : Finset ι) (m : ℕ) : Finset (ι → Draw σ (Fin N)) :=
  anyFail S B (tests m) (displacement L)

theorem exceptional_bound (B : Finset ι)
    (hm : 128 ≤ m) (hs : 10 ≤ Fintype.card σ) (he : Even (Fintype.card σ))
    (hp : ∀ i ∈ B, (S i).Q < ((S i).P+1)^4)
    (hl : ∀ i ∈ B, (S i).P*2^(L i) ≤ 2^(m-1)) (hn : 2^m*m^2 ≤ N)
    (hb : 2*allowance (Fintype.card σ)*B.card ≤ m)
    (hw : (2:ℝ)^(96*m) ≤ (∏ i ∈ B, (wt S i:ℝ))^(Fintype.card σ ^ 2)) :
    ((exceptional (σ := σ) (N := N) S L B m).card : ℝ) ≤
      1 / ((m:ℝ)*(m+1)) * Fintype.card (ι → Draw σ (Fin N)) :=
  budget S B (tests m) hm hs he hp
    (fun _v hv i hi => range_disp L i hv (hl i hi) hn) (tests_card m) hb hw

/-- Every start giving a repeated letter in the band must also meet the
vector lists on indices carrying at least half the total log weight. -/
theorem retained (B : Finset ι) {ω : ι → Draw σ (Fin N)}
    (hω : ω ∉ exceptional S L B m) (hd : 2^(m-1) < d ∧ d ≤ 2^m)
    (hr : 1 ≤ r ∧ r ≤ m^2) :
    ∃ G ⊆ B, (∏ i ∈ B, (wt S i:ℝ)) ≤ (∏ i ∈ G, (wt S i:ℝ))^2 ∧
      (∀ i ∈ G, (listAt S L ω d r i).card * (S i).F ^ (Fintype.card σ / 2) ≤
        factor (Fintype.card σ) * (S i).Q ^ Fintype.card σ) ∧
      (∀ (n : ℝ) (a b : ℤ), b-a = r →
        (∀ i ∈ B, (sample L ω n d i).letter (S i) a =
          (sample L ω n d i).letter (S i) b) →
        ∀ i ∈ G, (sample L ω n d i).x (S i) a ∈ listAt S L ω d r i) := by
  obtain ⟨G,hsub,hw,hg⟩ := success S B (tests m) hω (test_mem.mpr ⟨hd,hr⟩)
  refine ⟨G,hsub,hw,fun i hi => allowed_bound (S i) (hg i hi),?_⟩
  exact fun n _a _b he hl i hi => repeat_at S L ω n i he (hl i (hsub hi))

#print axioms repeat_at
#print axioms exceptional_bound
#print axioms retained
end MatrixProb
