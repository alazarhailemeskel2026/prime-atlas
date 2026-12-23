import MatrixProbMinor
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Product counting for a finite matrix draw

Use independent choices from one finite alphabet at all s+s² coordinates.
The first s choices are unconstrained. A scalar bin has mass at most K/P,
so a fixed matrix has mass at most (K/P)^(s²). Combining this with the
maximal-minor count yields a bad-scale fraction at most
28^(s²) 4^s K^(s²) / P^((s/2)²), with s/2 rounded down.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb
variable {σ α : Type*}

abbrev Draw (σ α : Type*) := (σ ⊕ (σ × σ)) → α

def fromDraw (f : α → ℤ) (ω : Draw σ α) (i j : σ) : ℤ :=
  f (ω (.inr (i,j)))

variable [Fintype α]

structure Single (f : α → ℤ) (K : ℝ) (P : ℕ) : Prop where
  inBin : ∀ x, 0 ≤ f x ∧ f x < P
  nonneg : 0 ≤ K
  bound : ∀ b, ((univ.filter (fun x => f x = b)).card : ℝ) ≤ K / P * Fintype.card α

variable [Fintype σ]

def pre (f : α → ℤ) (Y : σ → σ → ℤ) : (σ ⊕ (σ × σ)) → Finset α
  | .inl _ => univ
  | .inr p => univ.filter fun x => f x = Y p.1 p.2

theorem fiber_eq (f : α → ℤ) (Y : σ → σ → ℤ) :
    (univ.filter fun ω : Draw σ α => fromDraw f ω = Y) =
      Fintype.piFinset (pre f Y) := by
  ext ω
  simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
  constructor
  · rintro rfl k
    cases k with
    | inl i => exact mem_univ _
    | inr p => exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro h
    funext i j
    exact (mem_filter.mp (h (.inr (i,j)))).2

variable {P : ℕ} {K : ℝ} {f : α → ℤ}

theorem fiber_mass (hf : Single f K P) (Y : σ → σ → ℤ) :
    ((univ.filter fun ω : Draw σ α => fromDraw f ω = Y).card : ℝ) ≤
      (K/P) ^ (Fintype.card σ ^ 2) * Fintype.card (Draw σ α) := by
  let s := Fintype.card σ
  let a : ℝ := Fintype.card α
  rw [fiber_eq,Fintype.card_piFinset,Fintype.prod_sum_type,Nat.cast_mul,Nat.cast_prod,
    Nat.cast_prod]
  have hl : (∏ i : σ, ((pre f Y (.inl i)).card : ℝ)) = a^s := by
    simp [pre,a,s]
  have hr : (∏ p : σ × σ, ((pre f Y (.inr p)).card : ℝ)) ≤
      (K/P*a)^(s^2) := by
    calc
      _ ≤ ∏ _p : σ × σ, K/P*a := by
        exact prod_le_prod (fun _ _ => Nat.cast_nonneg _)
          (fun p _ => hf.bound (Y p.1 p.2))
      _ = _ := by rw [prod_const,card_univ,Fintype.card_prod,← sq]
  rw [hl]
  calc
    _ ≤ a^s * (K/P*a)^(s^2) :=
      mul_le_mul_of_nonneg_left hr (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by
      unfold Draw
      rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_prod,← sq,
        Nat.cast_pow,pow_add,mul_pow,mul_left_comm]

variable (S : Scale) [Fact S.Q.Prime]

def bad (f : α → ℤ) : Finset (Draw σ α) :=
  univ.filter fun ω => ¬ Good S (fromDraw f ω)

theorem bad_mass (hf : Single f K S.P) :
    ((bad (σ := σ) S f).card : ℝ) ≤
      ((choices (Fintype.card σ) : ℝ) *
        (S.P : ℝ) ^ (Fintype.card σ ^ 2 - loss (Fintype.card σ))) *
      ((K / S.P) ^ (Fintype.card σ ^ 2) * Fintype.card (Draw σ α)) := by
  obtain ⟨B,hB,hall⟩ := bad_cost (σ := σ) S
  let H := fun Y => (univ.filter fun ω : Draw σ α => fromDraw f ω = Y)
  have hs : bad S f ⊆ B.biUnion H := by
    intro ω hω
    have hy : Entry S (fromDraw f ω) := fun _ _ => hf.inBin _
    refine mem_biUnion.mpr ⟨fromDraw f ω,hall _ ⟨hy,(mem_filter.mp hω).2⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hm : (bad (σ := σ) S f).card ≤ ∑ Y ∈ B, (H Y).card :=
    (card_le_card hs).trans card_biUnion_le
  let t := (K / S.P) ^ (Fintype.card σ ^ 2) * Fintype.card (Draw σ α)
  have ht : 0 ≤ t := mul_nonneg (pow_nonneg (div_nonneg hf.nonneg (Nat.cast_nonneg _)) _)
    (Nat.cast_nonneg _)
  calc
    _ ≤ ((∑ Y ∈ B, (H Y).card : ℕ) : ℝ) := Nat.cast_le.mpr hm
    _ = ∑ Y ∈ B, ((H Y).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _Y ∈ B, t := sum_le_sum (fun Y _ => fiber_mass hf Y)
    _ = B.card * t := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) ht

def pay (K : ℝ) (s P : ℕ) := (choices s : ℝ) * K^(s^2) / (P : ℝ)^loss s

theorem matrix_bad (hf : Single f K S.P) :
    ((bad (σ := σ) S f).card : ℝ) ≤ pay K (Fintype.card σ) S.P *
      Fintype.card (Draw σ α) := by
  apply (bad_mass S hf).trans
  let s := Fintype.card σ
  have hl : loss s ≤ s^2 := Nat.pow_le_pow_left (Nat.div_le_self _ _) _
  have hpow : (S.P : ℝ)^(s^2-loss s) * (S.P:ℝ)^loss s = (S.P:ℝ)^(s^2) := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  have hp : (0:ℝ) < S.P := by exact_mod_cast S.ppos
  apply le_of_eq
  unfold pay
  rw [div_pow]
  have e (c t n : ℝ) :
      (c * (S.P:ℝ)^(s^2-loss s)) * (t / (S.P:ℝ)^(s^2) * n) =
        c*t / (S.P:ℝ)^loss s * n := by
    rw [← hpow]
    field_simp
  exact e _ _ _

#print axioms fiber_mass
#print axioms matrix_bad
end MatrixProb
