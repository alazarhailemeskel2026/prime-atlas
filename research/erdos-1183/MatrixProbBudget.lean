import MatrixProbBand

/-!
# A finite numerical criterion for controlling all steps and gaps

Use products in place of logarithms. The band hypotheses are the lower
bound W^(s²) ≥ 2^(96m) and a linear allowance for its number of indices.
They have slack for a fourth-power band with total bit cost
cρm/4 + O(m^(3/4)) and scρ > 512. The side length s is even and at least
10. Up to 2^m m² distinct displacement tests are included.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb

def power (s : ℕ) := loss s / 8
def allowance (s : ℕ) := 10 * s ^ 2 + 2

theorem power_le (s : ℕ) : 8 * power s ≤ loss s := Nat.mul_div_le _ _

theorem power_ge {s : ℕ} (hs : 10 ≤ s) (he : Even s) :
    s ^ 2 ≤ 48 * power s := by
  obtain ⟨t,rfl⟩ := he
  have ht : 5 ≤ t := by omega
  have hh : (t+t) / 2 = t := by omega
  have h1 : 25 ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
  have h2 : t+t = 2*t := by omega
  rw [power,loss,hh,h2,mul_pow]
  omega

/-- A simple exponential cap on the per-index charge. -/
theorem base_limit (s : ℕ) :
    2 * base s (power s) ≤ (2:ℝ)^allowance s := by
  have hs : s ≤ s^2 := Nat.le_self_pow (by decide) s
  have hp : 8*power s ≤ s^2 := (power_le s).trans (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
  have hc : (choices s:ℝ) ≤ (2:ℝ)^(7*s^2) := by
    unfold choices
    push_cast
    calc
      _ ≤ ((2:ℝ)^5)^(s^2) * (2^s * 2^s) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hmain : (choices s:ℝ) * 4^(s^2) * 16^(2*power s) ≤ (2:ℝ)^(10*s^2) := by
    calc
      _ ≤ (2:ℝ)^(7*s^2) * 4^(s^2) * 16^(2*power s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [show (4:ℝ)=2^2 by norm_num,show (16:ℝ)=2^4 by norm_num,
          ← pow_mul,← pow_mul,← pow_add,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (1:ℝ) ≤ 2^(10*s^2) := one_le_pow₀ (by norm_num)
  rw [base,allowance,pow_add]
  linarith only [hmain,h1]

theorem poly {m : ℕ} (hm : 128 ≤ m) : m^10 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : 128*(m+1) ≤ 129*m := by omega
    have h' := Nat.pow_le_pow_left h 10
    rw [mul_pow,mul_pow] at h'
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (128:ℕ)^10 by decide)
    calc
      _ ≤ _ := h'
      _ ≤ (128^10*2)*2^m := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [mul_assoc,pow_succ' 2 m]

theorem poly_real {m : ℕ} (hm : 128 ≤ m) : ((m:ℝ)^5)^2 ≤ 2^m := by
  rw [← pow_mul]
  exact_mod_cast poly hm

theorem expense {s b m t : ℕ} (hm : 128 ≤ m) (ht : t ≤ 2^m*m^2)
    (hb : 2*allowance s*b ≤ m) :
    ((m:ℝ)*(m+1)) * (t * (2*base s (power s))^b) ≤ 2^(2*m) := by
  have ha : 0 ≤ 2 * base s (power s) :=
    mul_nonneg (by norm_num) (zero_le_one.trans (base_one _ _))
  have h0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hp : ((m:ℝ)*(m+1))*m^2 ≤ m^5 := by
    have hx : (m:ℝ)+1 ≤ m^2 := by
      have hu : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith
    calc
      _ ≤ ((m:ℝ)*m^2)*m^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx h0) (by positivity)
      _ = _ := by ring
  have ht' : (t:ℝ) ≤ (2:ℝ)^m*m^2 := by exact_mod_cast ht
  have hc : ((2 * base s (power s))^b)^2 ≤ 2^m := by
    apply (pow_le_pow_left₀ (pow_nonneg ha b) (pow_le_pow_left₀ ha (base_limit s) b) 2).trans
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hmix : (m:ℝ)^5 * (2*base s (power s))^b ≤ 2^m := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,sq ((2:ℝ)^m)]
    exact mul_le_mul (poly_real hm) hc (sq_nonneg _) (by positivity)
  calc
    _ ≤ ((m:ℝ)*(m+1)) * ((2^m*m^2) * (2*base s (power s))^b) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' (pow_nonneg ha b))
        (by positivity)
    _ = (2:ℝ)^m * (((m*(m+1))*m^2) * (2*base s (power s))^b) := by ring
    _ ≤ (2:ℝ)^m * ((m:ℝ)^5 * (2*base s (power s))^b) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (pow_nonneg ha b))
        (by positivity)
    _ ≤ (2:ℝ)^m * 2^m := mul_le_mul_of_nonneg_left hmix (by positivity)
    _ = _ := by rw [← pow_add,two_mul m]

theorem major {s m : ℕ} {W : ℝ} (hs : 10 ≤ s) (he : Even s) (hw : 1 ≤ W)
    (h : (2:ℝ)^(96*m) ≤ W^(s^2)) : (2:ℝ)^(2*m) ≤ W^power s := by
  have hp : 0 ≤ W := zero_le_one.trans hw
  apply le_of_pow_le_pow_left₀ (by decide : (48:ℕ) ≠ 0) (pow_nonneg hp _)
  rw [← pow_mul,← pow_mul,show 2*m*48 = 96*m by omega,mul_comm (power s)]
  exact h.trans (pow_le_pow_right₀ hw (power_ge hs he))

variable {σ ι ν : Type*} [Fintype σ] {N m : ℕ}
variable (S : ι → Scale)

theorem weight_one (B : Finset ι) : 1 ≤ ∏ i ∈ B, (wt S i : ℝ) := by
  calc
    _ = ∏ _i ∈ B, (1:ℝ) := (prod_const_one).symm
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => zero_le_one)
      intro i _
      unfold wt
      exact_mod_cast (S i).qpos

/-- A sufficient band budget for the probability bound across all tests.
The sum over all m beyond any finite threshold telescopes. -/
theorem budget [∀ i, Fact (S i).Q.Prime] [Fintype ι] (B : Finset ι) (L : Finset ν) {a : ν → ι → ℝ}
    (hm : 128 ≤ m) (hs : 10 ≤ Fintype.card σ) (he : Even (Fintype.card σ))
    (hp : ∀ i ∈ B, (S i).Q < ((S i).P+1)^4)
    (ha : ∀ v ∈ L, ∀ i ∈ B, ((S i).P:ℝ) ≤ a v i ∧ a v i ≤ N)
    (ht : L.card ≤ 2^m*m^2) (hb : 2*allowance (Fintype.card σ)*B.card ≤ m)
    (hw : (2:ℝ)^(96*m) ≤ (∏ i ∈ B, (wt S i:ℝ))^(Fintype.card σ ^ 2)) :
    ((anyFail (σ := σ) (N := N) S B L a).card : ℝ) ≤
      1 / ((m:ℝ)*(m+1)) * Fintype.card (ι → Draw σ (Fin N)) :=
  simultaneous S B L (by omega) (power_le _) hp ha
    ((expense hm ht hb).trans (major hs he (weight_one S B) hw))

#print axioms expense
#print axioms major
#print axioms budget
end MatrixProb
