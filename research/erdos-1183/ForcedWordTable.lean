import GeoLabelMatrixLow
import MatrixProbIndices
import MatrixProbExperiment

/-!
# One table for a finite draw

Use the actual fourth-power rows of the schedule and the normalized
coefficients of the draw on the finite coordinate space. The total
table repeats the row address cyclically beyond that space. All
agreement lemmas below ask that the exponent be in range. The rule
for matrix marks is a parameter.
-/

set_option autoImplicit false
open MatrixLabel MatrixProb
noncomputable section

namespace ForcedWord
namespace Band

variable {σ γ ι : Type} {M : GeoLabel.Table σ γ}
  {D : ι → Scale} {L : ι → ℕ} {N : ℕ} {ω : ι → Draw σ (Fin N)}
  {j : ℕ} {i : ι}

/-- The random row used at i supplied the coefficients at j. -/
structure Reads (M : GeoLabel.Table σ γ) (D : ι → Scale) (L : ι → ℕ)
    (ω : ι → Draw σ (Fin N)) (j : ℕ) (i : ι) : Prop where
  scale : D i = M.scale j
  level : L i = j^4
  xi : ∀ a, M.xi j a = ((ω i (.inl a)).val:ℝ)/N
  zeta : ∀ a b, M.zeta j a b = ((ω i (.inr (a,b))).val:ℝ)/N

theorem Reads.sample_eq (h : Reads M D L ω j i) (x d : ℕ) :
    sample L ω x d i = M.sample x d 0 j := by
  simp only [sample,GeoLabel.Table.sample,h.level,Nat.cast_zero,zero_mul,add_zero,
      funext h.xi,funext (fun a => funext (h.zeta a))]

theorem Reads.word [Fintype σ] (h : Reads M D L ω j i) (x d z : ℕ) :
    (sample L ω x d i).letter (D i) z = M.value x d z j := by
  rw [h.sample_eq,h.scale]
  simpa only [MatrixLabel.offset,Nat.cast_zero,sub_zero] using
    M.shift x d j (⟨0,Nat.succ_pos z⟩ : Fin (z+1)) (⟨z,Nat.lt_succ_self z⟩ : Fin (z+1))

variable {T s : ℕ} {c : ℝ}
  (hT : 0 < T) (G : MatrixLabel.Schedule s c)
  (w : Fin T → Draw σ (Fin N)) (mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ)

def table : GeoLabel.Table σ γ where
  first := G.first
  positive := G.positive
  scale := G.scale
  xi j a := ((w (MatrixLabel.index hT (j^4)) (.inl a)).val:ℝ) / N
  zeta j a b := ((w (MatrixLabel.index hT (j^4)) (.inr (a,b))).val:ℝ) / N
  xi_le j a := (sample_valid Fin.val w 0 0 (MatrixLabel.index hT (j^4))).xi_bound a
  zeta_le j a b := (sample_valid Fin.val w 0 0 (MatrixLabel.index hT (j^4))).zeta_bound a b
  mark := mark

theorem table_reads (hj : j^4 < T) :
    Reads (table hT G w mark) (scheduled G) Fin.val w j (MatrixLabel.index hT (j^4)) :=
  ⟨scheduled_at G hT hj,MatrixLabel.index_val hT hj,fun _ => rfl,fun _ _ => rfl⟩

theorem table_sample (hj : j^4 < T) (x d : ℕ) :
    sample Fin.val w x d (MatrixLabel.index hT (j^4)) =
      (table hT G w mark).sample x d 0 j :=
  (table_reads hT G w mark hj).sample_eq x d

theorem table_word [Fintype σ] (hj : j^4 < T) (x d z : ℕ) :
    (sample Fin.val w x d (MatrixLabel.index hT (j^4))).letter (G.scale j) z =
      (table hT G w mark).value x d z j := by
  have he := (table_reads hT G w mark hj).word x d z
  rwa [scheduled_at G hT hj] at he

theorem table_sized (hc : 0 ≤ c) :
    (table hT G w mark).Sized (4*c/s) := by
  refine ⟨by positivity,?_⟩
  intro j hj
  have hp : (0:ℝ) < (G.scale j).Q := by exact_mod_cast (G.scale j).qpos
  rw [div_mul_eq_mul_div]
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mpr (G.interval j hj).2

#print axioms Reads.sample_eq
#print axioms Reads.word
#print axioms table
#print axioms table_reads
#print axioms table_sample
#print axioms table_word
#print axioms table_sized

end Band
end ForcedWord
