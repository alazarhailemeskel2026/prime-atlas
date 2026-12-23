import SumsetModerateGiant
import MaskInductionPacking

/-!
# The two gains for the induction on long intervals

The displacement and progression found in a persistent product are fixed
before looking at the testing windows. The first branch uses the support
cardinality as group index. The second uses the ceiling of 2000 times
the support deficit. A small part of the k-dependent gain pays for
rounding the latter ceiling.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace LongProgression

variable {θ : Params} {k d M L j : ℕ} {a : ℤ} {T : Finset ℤ} {F : Factor}

def rate (θ : Params) : ℝ := sigma θ / 400

def front (θ : Params) : ℝ := rho θ / 40

theorem rate_gap (θ : Params) : 0 < rate θ - packRate θ := by
  unfold rate
  linarith only [packRate_le θ, sigma_pos θ]

theorem front_pos (θ : Params) : 0 < front θ := div_pos (rho_pos θ) (by norm_num)

theorem keep_decay (θ : Params) (k j : ℕ) :
    (2:ℝ)^(-rho θ*((k:ℝ)+j)/10) ≤ decay (front θ) k * decay (rate θ) j := by
  rw [decay,decay,← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold front rate sigma
  linarith only [mul_nonneg (rho_pos θ).le (Nat.cast_nonneg k),
    mul_nonneg (rho_pos θ).le (Nat.cast_nonneg j)]

theorem change_decay (hk : 0 < k) (θ : Params) (H : Candidate) :
    (2:ℝ)^(-rho θ*((k:ℝ)+deficit H)/20) ≤
      decay (front θ) k * decay (rate θ) ⌈2000*deficit H⌉₊ := by
  rw [decay,decay,← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := deficit_ge_one H
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2000 * deficit H by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hk' (rho_pos θ).le
  have h₂ := mul_le_mul_of_nonneg_left ceil.le (rho_pos θ).le
  unfold front rate sigma
  linarith only [h₁,h₂,rho_pos θ]

structure Offer where
  b : ℕ
  e : ℤ
  η : ℤ
  m : ℕ
  t : ℕ

def Offer.start (u : Offer) (a : ℤ) := a + u.e + u.η

structure Wins (u : Offer) (θ : Params) (M : ℕ) (F : Factor) (T : Finset ℤ)
    (a : ℤ) (k d : ℕ) : Prop where
  point : u.e ∈ supp F.H
  small : |u.η| ≤ ((k*d:ℕ):ℤ)
  run : Run (maskSum T (supp F.H)) u.m (u.start a) u.t
  length : k ≤ u.m
  step : u.t ≤ d
  group : u.b < F.z → 2000 * deficit F.H ≤ u.b ∧ F.d ≤ M*d
  saving : (F.H.size:ℝ)*progCost θ u.m (maskSum T (supp F.H)).card ≤
    progCost θ k T.card * (decay (front θ) k * decay (rate θ) u.b)

theorem wins_of_giant (hk : 0 < k) (ht : Run T k a d)
    (hg : SumsetModerate.Giant θ M T F.H a d k F.d F.l) :
    ∃ u : Offer, Wins u θ M F T a k d := by
  have hp : 0 ≤ progCost θ k T.card := Real.rpow_nonneg (by norm_num) _
  rcases hg with ⟨_,h⟩ | ⟨_,hd,c,t,m,⟨i,hi,e,he,eq⟩,hr,hm,ht',h⟩
  · refine ⟨⟨F.z,0,0,k,d⟩,supp_zero _,?_,?_,le_rfl,le_rfl,
      fun h => (Nat.lt_irrefl _ h).elim,
      h.trans (mul_le_mul_of_nonneg_left (keep_decay θ k F.z) hp)⟩
    · simp; positivity
    · simpa only [Offer.start,add_zero] using ht.subset
        (left_subset_sum _ (supp_zero F.H))
  · refine ⟨⟨⌈2000*deficit F.H⌉₊,e,(i:ℤ)*d,m,t⟩,he,?_,?_,hm,ht',
      fun _ => ⟨Nat.le_ceil _,hd⟩,h.trans (mul_le_mul_of_nonneg_left
        (change_decay hk θ F.H) hp)⟩
    · change |(i:ℤ)*d| ≤ ((k*d:ℕ):ℤ)
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.mul_le_mul_right d hi.le
    · change Run _ m (a+e+(i:ℤ)*d) t
      rwa [add_right_comm,← eq]

/-- The range for the large-weight lemma is fixed before the input. -/
def GiantAt (θ : Params) (M K : ℕ) : Prop :=
  ∀ (F : Factor) (T : Finset ℤ) (a : ℤ) (k d L : ℕ),
    K ≤ k → Run T k a d → d^25 ≤ L →
    (T.card : ℝ) ≤ (L : ℝ)^(0.0005:ℝ) → (F.z : ℝ) ≤ (L : ℝ)^(0.0005:ℝ) →
    (∃ p, L ≤ F.H.weight p) →
    ∃ u : Offer, Wins u θ M F T a k d

theorem GiantAt.mono {K K' : ℕ} (h : GiantAt θ M K) (he : K ≤ K') :
    GiantAt θ M K' :=
  fun F T a k d L hk => h F T a k d L (he.trans hk)


#print axioms rate_gap
#print axioms wins_of_giant
#print axioms GiantAt.mono
end LongProgression
