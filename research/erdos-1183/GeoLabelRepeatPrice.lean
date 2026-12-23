import GeoLabelRates
import GeoLabelShell
import Mathlib.Algebra.BigOperators.Fin
import GeoLabelException
import GeoLabelUniform
import GeoLabelPeriod
import GeoLabelPrices

/-!
# Counting a floor of a quadratic with one bounded auxiliary floor

Once the carries are fixed the branch at the exceptional coordinate
is a floor of a three-parameter linear form. The observable squared
norm is then a quadratic in the position, carry, and branch. Using
all sixteen entries in the coefficient matrix keeps the dimension
independent of the number of summands in the norm.
-/

set_option autoImplicit false

namespace GeoLabel.Quadratic

open MatrixLabel Finset

noncomputable section

abbrev Vector := Fin 4 → ℝ
abbrev Tensor := Fin 4 × Fin 4 → ℝ

def vector (a b c d : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def linear (v a : Vector) := ∑ i, v i * a i

theorem linear_eq (a b c d x y z : ℝ) :
    linear (vector 1 x y z) (vector a b c d) = a + x*b + y*c + z*d := by
  rw [linear, Fin.sum_univ_four]
  change 1*a + x*b + y*c + z*d = _
  rw [one_mul]

def form (v : Vector) (A : Tensor) :=
  ∑ p, A p * (v p.1 * v p.2)

theorem form_affine (v : Vector) : IsAffine (form v) := by
  intro x y t
  simp only [form, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
    sum_const_zero, sub_zero, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

variable {ι : Type} [Fintype ι]

def gram (q : ℝ) (a : ι → Vector) (p : Fin 4 × Fin 4) :=
  ∑ t, q^2 * a t p.1 * a t p.2

theorem expansion (q : ℝ) (a : ι → Vector) (v : Vector) :
    q^2 * energy (fun t : ι => linear v (a t)) = form v (gram q a) := by
  unfold form gram
  simp_rw [sum_mul]
  rw [sum_comm, energy, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [sq (linear v (a t)), linear, sum_mul_sum, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

variable {k : ℕ}

def branch (p : Fin k → ℤ) (i : Fin k) (u : Fin 3 → ℝ) : ℝ :=
  u 0 + i.val * u 1 + p i * u 2

theorem branch_affine (p : Fin k → ℤ) (i : Fin k) : IsAffine (branch p i) := by
  intro x y t
  simp only [branch, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

def values (p : Fin k → ℤ) (u : Fin 3 → ℝ) (i : Fin k) : ℤ :=
  ⌊branch p i u⌋

def features (p e : Fin k → ℤ) (i : Fin k) := vector 1 i.val (p i) (e i)

def Represents (p w : Fin k → ℤ) (u : Fin 3 → ℝ) (A : Tensor) : Prop :=
  (∀ i, |values p u i| ≤ 1) ∧
  ∀ i, ⌊form (features p (values p u) i) A⌋ = w i

def price (k R : ℕ) :=
  regions (k*3) 3 * regions (k*(2*R+1)) 16

theorem cost {α : Type*} {P : α → Prop} (p : Fin k → ℤ) (w : α → Fin k → ℤ) (R : ℕ)
    (hw : ∀ a, P a → ∀ i, |w a i| ≤ (R:ℤ))
    (he : ∀ a, P a → ∃ u A, Represents p (w a) u A) :
    Cost P w (price k R) := by
  classical
  have hex (a : α) : ∃ u A, P a → Represents p (w a) u A := by
    by_cases h : P a
    · obtain ⟨u,A,hA⟩ := he a h
      exact ⟨u,A,fun _ => hA⟩
    · exact ⟨0,0,fun ha => (h ha).elim⟩
  choose u A hA using hex
  have h₁ : Cost P (fun a => values p (u a)) (regions (k*3) 3) := by
    have hv := Cost.floors (P:=P) (branch p) (branch_affine p) u (fun _ => 0) 1
      (fun a ha i => by simpa only [sub_zero,Nat.cast_one] using (hA a ha).1 i)
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hv
    exact hv
  unfold price
  apply h₁.branch
  intro e
  let Q (a : α) := P a ∧ values p (u a) = e
  have hf (a) (ha : Q a) (i : Fin k) : ⌊form (features p e i) (A a)⌋ = w a i := by
    rw [← ha.2]
    exact (hA a ha.1).2 i
  have h₂ := Cost.floors (P:=Q) (fun i => form (features p e i))
    (fun i => form_affine _) A (fun _ => 0) R (fun a ha i => by
      rw [sub_zero,hf a ha i]
      exact hw a ha.1 i)
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h₂
  apply h₂.determines
  intro a ha b hb h
  funext i
  exact (hf a ha i).symm.trans ((congrFun h i).trans (hf b hb i))

#print axioms expansion
#print axioms cost

end
end GeoLabel.Quadratic

/-!
# Writing the norm floors in the bounded quadratic form

After fixing the carry word, each real lift is affine in the position
and the carry. One integer floor gives the change of centering at the
exceptional coordinate. The expansion into a Gram matrix uses four
features for all coordinates, regardless of the geometric dimension.
-/

namespace GeoLabel

open MatrixLabel Quadratic

noncomputable section

variable {ℓ k x d : ℕ}

def carryAt (ℓ x d k : ℕ) (i : Fin k) := (samples ℓ x d).carry (atPos i)

def sphereWord (ℓ x d k : ℕ) (i : Fin k) : ℤ := sphere ℓ (x+i.val*d)

private theorem phase_ticks (x d z : ℕ) (t : Fin (dim ℓ)) :
    phaseAt ℓ x d z t = adaptiveFreq ℓ t * (samples ℓ x d).ticks z := by
  rw [ticks_eq]
  unfold phaseAt phase gridRound adaptiveFreq
  ring

namespace Correction

variable (C : Correction ℓ k x d)

def intercept (t : Fin (dim ℓ)) :=
  adaptiveFreq ℓ t * ⌊(samples ℓ x d).a⌋ - nearest (lifted ℓ x d t (C.shifts t) 0)

def slope (t : Fin (dim ℓ)) :=
  adaptiveFreq ℓ t * ⌊(samples ℓ x d).d⌋ - C.shifts t

def delta (i : Fin k) : ℤ :=
  nearest (lifted ℓ x d C.exceptional (C.shifts C.exceptional) i.val) -
    nearest (lifted ℓ x d C.exceptional (C.shifts C.exceptional) 0)

def point (j : Fin 3) :=
  if j = 0 then C.intercept C.exceptional + 1/2
  else if j = 1 then C.slope C.exceptional else adaptiveFreq ℓ C.exceptional

def coeffs (t : Fin (dim ℓ)) :=
  vector (C.intercept t) (C.slope t) (adaptiveFreq ℓ t)
    (if t = C.exceptional then -1 else 0)

private theorem affine (t : Fin (dim ℓ)) (i : Fin k) :
    lifted ℓ x d t (C.shifts t) i.val - nearest (lifted ℓ x d t (C.shifts t) 0) =
    C.intercept t + i.val * C.slope t + carryAt ℓ x d k i * adaptiveFreq ℓ t := by
  rw [lifted, phase_ticks, Grid.ticks_eq]
  unfold intercept slope carryAt atPos
  push_cast
  ring

private theorem branch_eq (i : Fin k) :
    values (carryAt ℓ x d k) C.point i = C.delta i := by
  let t := C.exceptional
  let f := lifted ℓ x d t (C.shifts t)
  have he : branch (carryAt ℓ x d k) i C.point = f i.val + 1/2 - nearest (f 0) := by
    change C.intercept t + 1/2 + i.val * C.slope t +
      carryAt ℓ x d k i * adaptiveFreq ℓ t = _
    have h : f i.val - nearest (f 0) =
        C.intercept t + i.val * C.slope t + carryAt ℓ x d k i * adaptiveFreq ℓ t :=
      C.affine t i
    linarith only [h]
  rw [values, he, Int.floor_sub_intCast]
  rfl

private theorem coordinate (i : Fin k) (t : Fin (dim ℓ)) :
    linear (features (carryAt ℓ x d k) (values (carryAt ℓ x d k) C.point) i) (C.coeffs t) =
      Y (grid ℓ) (coeff ℓ) (radix ℓ) x d i.val t := by
  rw [features, coeffs, linear_eq, C.branch_eq, ← C.affine t i,
    ← lifted_center (x:=x) (d:=d) t (C.shifts t) i.val]
  by_cases ht : t = C.exceptional
  · subst t
    rw [if_pos rfl, delta, Int.cast_sub, center]
    ring
  · rw [if_neg ht, mul_zero, add_zero, center, C.fixed t ht i.val i.isLt]

theorem represents :
    Represents (carryAt ℓ x d k) (sphereWord ℓ x d k) C.point
      (gram (radix ℓ) C.coeffs) := by
  constructor
  · intro i
    rw [C.branch_eq]
    exact C.jump i.val i.isLt
  · intro i
    rw [← expansion, sphereWord, sphere_at, normLabel]
    simp only [C.coordinate i]

#print axioms represents

end Correction

end
end GeoLabel

/-!
# The per-index norm word counts

At a high index carrying a short repeat, the positions witnessing
the repeat may vary between inputs. First count carries. Then count
the one bounded centering floor and the quadratic norm floors. At a
low index there is no repeat assumption and two site residues suffice.
-/

namespace GeoLabel

open MatrixLabel Finset Real

noncomputable section

variable {α : Type*} {P : α → Prop} {ℓ k m R r : ℕ}

private theorem region_cost (hm : 32 ≤ m) (hk : k ≤ m^2) (hr : r ≤ 16)
    (hR : 1 ≤ R) : regions (k*(2*R+1)) r ≤ (m*R)^65 := by
  have hp := Nat.le_mul_of_pos_right m hR
  have hw : 32 ≤ m*R := hm.trans hp
  have h₁ : 2*R+1 ≤ m*R := by
    have h := Nat.mul_le_mul_right R (show 3 ≤ m by omega)
    omega
  have h₂ : k*(2*R+1) ≤ (m*R)^3 := by
    rw [show 3 = 2+1 by decide, pow_succ]
    exact Nat.mul_le_mul (hk.trans (Nat.pow_le_pow_left hp _)) h₁
  have h₃ : 2*(k*(2*R+1))+1 ≤ (m*R)^4 := by
    have h := Nat.mul_le_mul_left ((m*R)^3) (show 3 ≤ m*R by omega)
    have hp' : 0 < (m*R)^3 := Nat.pow_pos (by omega)
    rw [show 4 = 3+1 by decide, pow_succ]
    omega
  apply (regions_le _ _).trans
  have h₄ : (2*(k*(2*R+1))+1)^r ≤ (m*R)^64 := by
    apply (Nat.pow_le_pow_left h₃ r).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [show 65 = 64+1 by decide,pow_succ,mul_comm]
  exact Nat.mul_le_mul h₄ (by omega)

private theorem repeat_cost (hm : 32 ≤ m) (hk : k ≤ m^2) (hR : 1 ≤ R) :
    carryPrice k * Quadratic.price k R ≤ (m*R)^233 := by
  have h₁ : regions (k*3) 3 ≤ m^65 := by
    simpa using region_cost hm hk (by decide : 3 ≤ 16) (le_refl 1)
  have hp := Nat.le_mul_of_pos_right m hR
  have h₂ := Nat.mul_le_mul (h₁.trans (Nat.pow_le_pow_left hp _))
    (region_cost hm hk (le_refl 16) hR)
  have h₃ := Nat.mul_le_mul
    ((carry_bound (by omega : 16 ≤ m) hk).trans (Nat.pow_le_pow_left hp _)) h₂
  rw [← pow_add, ← pow_add] at h₃
  exact h₃

theorem cost_sphere_lo (hl : 1 ≤ ℓ) (x d : α → ℕ) (k : ℕ) :
    Bits P (fun a => sphereWord ℓ (x a) (d a) k) (18 * (ℓ:ℝ)) := by
  let N := 2^(9*ℓ)
  have hp : 0 < N := by unfold N; positivity
  have hx : Cost P (fun a => x a % N) N := below_bound fun _ _ => Nat.mod_lt _ hp
  have hd : Cost P (fun a => d a % N) N := below_bound fun _ _ => Nat.mod_lt _ hp
  have hc := hx.pair hd
  unfold N at hc
  rw [← pow_add] at hc
  refine ((Bits.of_power (by decide : 1 ≤ 2) hc).bound ?_).determines ?_
  · push_cast
    rw [logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact le_of_eq (by ring)
  · intro a _ b _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    funext i
    unfold sphereWord
    apply congrArg Nat.cast
    apply sphere_mod hl (le_refl ℓ) (le_refl 9)
    rw [Nat.add_mod, Nat.add_mod (x b), h₁, Nat.mul_mod, Nat.mul_mod i.val (d b), h₂]

/-- The repeat witness need not be fixed along a fiber. -/
def Repeats (ℓ k x d : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < k ∧ j - i ≤ cutoff ℓ ∧ reading ℓ x d i = reading ℓ x d j

theorem cost_sphere_hi (h : Stable ℓ k) (hm : 32 ≤ m) (hk : k ≤ m^2) (x d : α → ℕ)
    (hr : ∀ a, P a → Repeats ℓ k (x a) (d a)) :
    Bits P (fun a => sphereWord ℓ (x a) (d a) k)
      (233 * (logb 2 m + (sphereBits ℓ:ℝ))) := by
  let R := 2^sphereBits ℓ
  have hR : 1 ≤ R := Nat.pow_pos (by decide)
  let w (a : α) := sphereWord ℓ (x a) (d a) k
  have hw (a) (i : Fin k) : |w a i| ≤ (R:ℤ) := by
    unfold w sphereWord
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (sphere_lt ℓ _).le
  have hc : Cost P (fun a => carryAt ℓ (x a) (d a) k) (carryPrice k) :=
    carries (fun a => samples ℓ (x a) (d a))
  have hp : Cost P w (carryPrice k * Quadratic.price k R) := by
    apply hc.branch
    intro p
    apply Quadratic.cost p w R (fun a _ => hw a)
    intro a ha
    obtain ⟨i,j,hij,hj,hg,he⟩ := hr a ha.1
    obtain ⟨C⟩ := correction_exists (x:=x a) (d:=d a) h hij hj hg he
    rw [← ha.2]
    exact ⟨_,_,C.represents⟩
  have hm' : 0 < m := by omega
  have hr' : 0 < R := hR
  apply (Bits.of_power (Nat.mul_pos hm' hr') (hp.bound (repeat_cost hm hk hR))).bound
  unfold R
  rw [Nat.cast_mul, logb_mul (by positivity) (by positivity), Nat.cast_pow, logb_pow]
  push_cast
  rw [logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one]

#print axioms cost_sphere_lo
#print axioms cost_sphere_hi

end
end GeoLabel
