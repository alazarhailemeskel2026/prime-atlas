import MatrixLabelGrowth
import GeoLabelRates

/-!
# Uniform costs for a matrix record at a single index

The length k and the common offset limit T satisfy k ≤ T ≤ m².
All layout, carry and polynomial overheads are bounded by one power
of m depending only on the fixed dimension. The logarithmic terms
for Q and F are kept separate for subsequent summation.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal
namespace Charge

def fee (s k T : ℕ) := layoutPrice s k T * wavePrice s k T (T+2)^s

def rare (s k T : ℕ) :=
  localPrice s k T (T^s) (repeatedRowPrice s k T (T+2))

def bundle (s k T : ℕ) :=
  fee s k T + fee s k T * T^s + fee s k T * ((9*T)^2*6^s) +
    rare s k T + (futurePrice s k + 1)

theorem poly (s : ℕ) : MatrixLabel.Poly (fun k => bundle s k k) := by
  have e := (Poly.layout s).mul ((Poly.wave s (Poly.length.add (Poly.const 2))).pow s)
  have p := (Poly.layout s).mul ((Poly.length.pow s).mul ((Poly.repeat_row s).pow s))
  have q := (((Poly.const 9).mul Poly.length).pow 2).mul (Poly.const (6^s))
  exact (((e.add (e.mul (Poly.length.pow s))).add (e.mul q)).add p).add (Poly.future s)

theorem mono {k T : ℕ} (s : ℕ) (hk : k ≤ T) : bundle s k T ≤ bundle s T T := by
  unfold bundle fee rare localPrice repeatedRowPrice repeatPrice futurePrice
    layoutPrice wavePrice floorPrice
  gcongr

def exponent (s : ℕ) := Classical.choose (poly s) + 100*s

variable {k T m : ℕ} {α β : Type} {P : α → Prop} {f : α → β}

theorem bundle_le (s : ℕ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2) :
    bundle s k T * (m^100)^s ≤ m^(exponent s) := by
  rw [exponent,pow_add,pow_mul]
  exact Nat.mul_le_mul_right _ ((mono s hk).trans (Classical.choose_spec (poly s) hm ht))

theorem basic (s : ℕ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2) :
    bundle s k T ≤ m^(exponent s) :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans (bundle_le s hm hk ht)

def Q (s : ℕ) (S : MatrixLabel.Scale) := (s:ℝ) * logb 2 S.Q
def F (s : ℕ) (S : MatrixLabel.Scale) := 2 * (s:ℝ) * logb 2 S.F
def rate (s m : ℕ) := (exponent s:ℝ) * logb 2 m

theorem Q_nonneg (s : ℕ) (S : MatrixLabel.Scale) : 0 ≤ Q s S :=
  mul_nonneg (Nat.cast_nonneg _) (logb_nonneg (by norm_num)
    (by exact_mod_cast (show 1 ≤ S.Q from S.qpos)))

theorem F_nonneg (s : ℕ) (S : MatrixLabel.Scale) : 0 ≤ F s S :=
  mul_nonneg (by positivity) (logb_nonneg (by norm_num)
    (by exact_mod_cast (show 1 ≤ S.F from S.fpos)))

theorem F_le (s : ℕ) (S : MatrixLabel.Scale) (h : S.F^100 ≤ S.Q) :
    F s S ≤ 2/100 * Q s S := by
  have hf : 0 < (S.F:ℝ) := by exact_mod_cast S.fpos
  have ht : logb 2 ((S.F:ℝ)^100) ≤ logb 2 S.Q :=
    logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)
  rw [logb_pow] at ht
  unfold F Q
  push_cast at ht
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) s)]

theorem qeq (s : ℕ) (S : MatrixLabel.Scale) :
    ((S.Q ^ s : ℕ) : ℝ) = (2:ℝ) ^ Q s S := by
  have hp : 0 < (S.Q:ℝ) := by exact_mod_cast S.qpos
  rw [Nat.cast_pow,Q,← logb_pow,rpow_logb (by norm_num) (by norm_num) (by positivity)]

theorem feq (s : ℕ) (S : MatrixLabel.Scale) :
    (((S.F^2)^s : ℕ):ℝ) = (2:ℝ) ^ F s S := by
  have hp : 0 < (S.F:ℝ) := by exact_mod_cast S.fpos
  rw [← pow_mul,Nat.cast_pow,F,show 2*(s:ℝ) = ((2*s:ℕ):ℝ) by push_cast; rfl,
    ← logb_pow,rpow_logb (by norm_num) (by norm_num) (by positivity)]

theorem meq (s : ℕ) (hm : 2 ≤ m) :
    ((m ^ exponent s : ℕ) : ℝ) = (2:ℝ) ^ rate s m := by
  have hp : 0 < (m:ℝ) := by positivity
  rw [Nat.cast_pow,rate,← logb_pow,rpow_logb (by norm_num) (by norm_num) (by positivity)]

def price (S : MatrixLabel.Scale) (s k T n : ℕ) :=
  localPrice s k T n (S.F^2 * wavePrice s k T (T+2))

theorem price_eq (S : MatrixLabel.Scale) (s k T n : ℕ) :
    price S s k T n = fee s k T * (n * (S.F^2)^s) := by
  unfold price fee localPrice
  rw [mul_pow]
  ring

theorem one (S : MatrixLabel.Scale) (s : ℕ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (h : Cost P f (price S s k T (S.Q^s))) :
    Bits P f (rate s m + (Q s S + F s S)) := by
  have h1 := basic s hm hk ht
  unfold bundle at h1
  rw [price_eq] at h
  refine ⟨_,h.bound (Nat.mul_le_mul_right _ (show fee s k T ≤ m ^ exponent s by omega)),?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,meq s hm,qeq,feq,
    rpow_add (by norm_num : (0:ℝ)<2),rpow_add (by norm_num : (0:ℝ)<2)]

theorem pair (S : MatrixLabel.Scale) (s : ℕ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (h : Cost P f (price S s k T (T^s))) :
    Bits P f (rate s m + F s S) := by
  have h1 := basic s hm hk ht
  unfold bundle at h1
  rw [price_eq,← mul_assoc] at h
  refine ⟨_,h.bound (Nat.mul_le_mul_right _ (show fee s k T * T^s ≤ m ^ exponent s by omega)),?_⟩
  rw [Nat.cast_mul,meq s hm,feq,rpow_add (by norm_num : (0:ℝ)<2)]

theorem cheap (s : ℕ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (h : Cost P f (rare s k T)) :
    Bits P f (rate s m) := by
  have h1 := basic s hm hk ht
  unfold bundle at h1
  exact ⟨_,h.bound (by omega : rare s k T ≤ m ^ exponent s),(meq s hm).le⟩

theorem small (S : MatrixLabel.Scale) (s : ℕ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (hF : S.F^100 ≤ S.Q) (hQ : S.Q ≤ m^100)
    (h : Cost P f (price S s k T (S.Q^s))) :
    Bits P f (rate s m + Q s S) := by
  have h₀ : S.F^2 ≤ m^100 := (Nat.pow_le_pow_right S.fpos (by decide : 2 ≤ 100)).trans
    (hF.trans hQ)
  have h₁ : fee s k T ≤ bundle s k T := by unfold bundle; omega
  have h₂ := (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₀ s)).trans (bundle_le s hm hk ht)
  rw [price_eq,mul_comm (S.Q^s),← mul_assoc] at h
  refine ⟨_,h.bound (Nat.mul_le_mul_right _ h₂),?_⟩
  rw [Nat.cast_mul,meq s hm,qeq,rpow_add (by norm_num : (0:ℝ)<2)]

#print axioms one
#print axioms pair
#print axioms small

end Charge
end MarkerReal
end
