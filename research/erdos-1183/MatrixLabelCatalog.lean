import MatrixLabelCode
import MatrixLabelActive
import MatrixLabelRates

/-!
# Verification of the finite test catalog

At every active scale the ticket list has size at most
2^(s+2) Q^(2s) F^(2s). We bound all suffix products in the catalog,
including the inverse mean prices and absolute coefficient sums.
The first-half and second-half alternatives for the modulus estimates
are checked at the full cap 2^(m/100), rounded down to an integer.
-/

set_option autoImplicit false

universe u
namespace MatrixLabel
open MatrixFreq Fourier Finset Real
open scoped Classical
noncomputable section

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {s m l : ℕ} {c : ℝ}

namespace Fourier
variable (S : Scale)

private theorem plus_one {n : ℕ} (hn : 0 < n) : n+1 ≤ 2*n := by omega

theorem ticket_card (σ : Type u) [Fintype σ] [DecidableEq σ] :
    Fintype.card (Ticket σ S) ≤
      2^(Fintype.card σ+2) * S.Q^(2*Fintype.card σ) * S.F^(2*Fintype.card σ) := by
  simp only [Ticket,RowData,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin]
  let s := Fintype.card σ
  have hq := S.qpos
  have hf := S.fpos
  apply (plus_one (by positivity)).trans
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (S.Q^s)
    (Nat.mul_le_mul_left (2^s) (plus_one (by positivity))))).trans
  dsimp only [s]
  rw [pow_add,mul_comm 2 (Fintype.card σ),pow_mul,pow_mul]
  exact le_of_eq (by ring)

def costQ (s : ℕ) : ℝ := (s:ℝ)*logb 2 (S.Q:ℝ)

theorem costQ_pow (s : ℕ) : (2:ℝ)^(costQ S s) = (S.Q:ℝ)^s := by
  have hq : 0 < (S.Q:ℝ) := by exact_mod_cast S.qpos
  rw [costQ,← logb_pow,rpow_logb (by norm_num) (by norm_num) (by positivity)]

theorem ticket_bits (σ : Type u) [Fintype σ] [DecidableEq σ] :
    (Fintype.card (Ticket σ S):ℝ) ≤
      (2:ℝ)^((Fintype.card σ:ℝ)+2+4*costQ S (Fintype.card σ)) := by
  let t := Fintype.card σ
  have he : (2:ℝ)^((t:ℝ)+2+4*costQ S t) =
      ((2^(t+2)*S.Q^(2*t)*S.Q^(2*t):ℕ):ℝ) := by
    rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_add (by norm_num : (0:ℝ)<2),
      show 4*costQ S t = costQ S t*((4:ℕ):ℝ) by push_cast; ring,
      rpow_mul_natCast (by norm_num),costQ_pow,rpow_natCast,rpow_two]
    push_cast
    rw [pow_add,mul_comm 2 t,pow_mul]
    ring
  rw [he,Nat.cast_le]
  exact (ticket_card S σ).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left S.F_le_Q _))

private theorem fee_lower (s : ℕ) :
    1/(S.Q:ℝ)^s ≤ feeX S s ∧
    1/((S.Q:ℝ)^s)^2 ≤ feeY S s := by
  have hq : 0 < (S.Q:ℝ) := by exact_mod_cast S.qpos
  have hf : 0 < (S.F:ℝ) := by exact_mod_cast S.fpos
  have he : (S.F:ℝ) ≤ S.Q := by exact_mod_cast S.F_le_Q

  constructor
  · rw [feeX,div_pow]
    exact div_le_div_of_nonneg_right (one_le_pow₀ weight_one) (by positivity)
  rw [feeY,div_pow,pow_right_comm]
  have hw := weight_pos
  exact div_le_div₀ (by positivity)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ weight_one)))
    (by positivity) (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hf.le he _) _)

theorem ticket_price (p : Ticket σ S) :
    (2:ℝ)^(-3*costQ S (Fintype.card σ)) ≤ (ticket S p).2 := by
  let t := Fintype.card σ
  have he : (2:ℝ)^(-3*costQ S t) = 1/(S.Q:ℝ)^t * (1/((S.Q:ℝ)^t)^2) := by
    rw [show -3*costQ S t = -(costQ S t*((3:ℕ):ℝ)) by push_cast; ring,
      rpow_neg (by norm_num),rpow_mul_natCast (by norm_num),costQ_pow]
    ring
  have hu : 1 ≤ (S.Q:ℝ)^t := one_le_pow₀ (by exact_mod_cast S.qpos)
  have h₁ : 1/(S.Q:ℝ)^t ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hu)
  have h₂ : 1/((S.Q:ℝ)^t)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using (one_le_pow₀ hu : 1 ≤ ((S.Q:ℝ)^t)^2))
  have h₃ := mul_le_of_le_one_right (by positivity : 0 ≤ 1/(S.Q:ℝ)^t) h₂
  rw [he]
  apply ticket_cases S p (fun _ b => 1/(S.Q:ℝ)^t * (1/((S.Q:ℝ)^t)^2) ≤ b)
  · exact h₃.trans h₁
  · exact fun _ _ => h₃.trans (fee_lower S t).1
  · exact fun _ _ _ _ => mul_le_mul (fee_lower S t).1 (fee_lower S t).2
      (by positivity) (le_trans (by positivity) (fee_lower S t).1)

theorem weight_four : weight ≤ 4 := by
  unfold weight
  nlinarith [Real.pi_pos,Real.pi_le_four]

def massRate (s : ℕ) := 6*s+8*s*s

theorem mass_bits (n : ℕ) (hn : 1 ≤ n) (hm : m ≤ 2^n) (s : ℕ) :
    testMass s m ≤ (2:ℝ)^(massRate s*n) := by
  have hw := weight_pos
  have h₁ : 6*weight*((m:ℝ)+2) ≤ (2:ℝ)^(7+n) := by
    have hh : (m:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hm
    have htwo : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    rw [pow_add]
    nlinarith [weight_four,Nat.cast_nonneg (α:=ℝ) m]

  have h₂ : weight ≤ (2:ℝ)^2 := weight_four.trans_eq (by norm_num)
  have h₃ : rowMass s m ≤ (2:ℝ)^(2*2+(7+n)*s) := by
    rw [pow_add,pow_mul,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hw.le h₂ _) (pow_le_pow_left₀ (by positivity) h₁ _)
      (by positivity) (by positivity)
  have h₄ : testMass s m ≤ (2:ℝ)^(2*s+(2*2+(7+n)*s)*s) := by
    rw [pow_add,pow_mul,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hw.le h₂ _) (pow_le_pow_left₀
      (zero_le_one.trans (rowMass_one _ _)) h₃ _)
      (pow_nonneg (zero_le_one.trans (rowMass_one s m)) s) (by positivity)
  apply h₄.trans
  apply pow_le_pow_right₀ (by norm_num)
  unfold massRate
  linarith [Nat.le_mul_of_pos_right s hn,Nat.le_mul_of_pos_right (s*s) hn]

end Fourier

def modulusCap (m : ℕ) := ⌊(2:ℝ)^((m:ℝ)/100)⌋₊

theorem modulus_le (m : ℕ) : (modulusCap m:ℝ) ≤ (2:ℝ)^((m:ℝ)/100) :=
  Nat.floor_le (by positivity)

theorem le_modulus {D : ℕ} (hD : (D:ℝ) ≤ (2:ℝ)^((m:ℝ)/100)) : D ≤ modulusCap m :=
  (Nat.le_floor_iff (by positivity)).mpr hD

theorem modulus_pos (m : ℕ) : 1 ≤ modulusCap m := by
  apply le_modulus
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem modulus_step {d : ℕ} (hm : 2 ≤ m) (hd : 2^(m-1) < d) : modulusCap m ≤ d := by
  apply Nat.le_trans _ hd.le
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_ofNat]
  apply (modulus_le m).trans
  rw [← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  linarith

namespace Schedule
variable (G : Schedule s c)

def catalog (σ : Type u) [Fintype σ] [DecidableEq σ] : Catalog.{u,u,u} (Coord σ) where
  Choice l := Ticket σ (G.atLevel l)
  choices _ := inferInstance
  test l p := (ticket (G.atLevel l) p).1
  M l p := (ticket (G.atLevel l) p).2
  R l := resolution (G.atLevel l)
  Q l := (G.atLevel l).Q

theorem choices (h : Smooth s c m) (hl : l ∈ G.active m) (hσ : Fintype.card σ = s) :
    (∏ j ∈ suffix (G.active m) l, (Fintype.card ((G.catalog σ).Choice j):ℝ)) ≤
      (2:ℝ)^(((m-l:ℕ):ℝ)/10) := by
  let B := suffix (G.active m) l
  let q (j : ℕ) := G.qBits (fourthCap j)
  have hc (j : ℕ) (_ : j ∈ B) : (Fintype.card ((G.catalog σ).Choice j):ℝ) ≤
      (2:ℝ)^((s:ℝ)+2+4*q j) := by
    have hz := ticket_bits (G.atLevel j) σ
    rw [hσ] at hz
    exact hz
  apply (prod_le_prod (fun _ _ => Nat.cast_nonneg _) hc).trans
  rw [← rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]

  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hb : (B.card:ℝ) ≤ slack m :=
    (Nat.cast_le.mpr (G.suffix_count m l)).trans h.cap_le
  have hh : 20*((s:ℝ)+2) ≤ margin s := by
    unfold margin
    nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  have hq : ∑ j ∈ B, q j ≤ ((m-l:ℕ):ℝ)/100 := G.suffix_hundredth h hl
  have h₁ := mul_le_mul hh hb (Nat.cast_nonneg _)
    (zero_le_one.trans (margin_one s))
  linarith [G.active_gap hl,Nat.cast_nonneg (α:=ℝ) (m-l)]

theorem prices (h : Smooth s c m) (hl : l ∈ G.active m) (hσ : Fintype.card σ = s)
    (x : (G.catalog σ).Pick (suffix (G.active m) l)) :
    (2:ℝ)^(-((m-l:ℕ):ℝ)/3) ≤ (G.catalog σ).budget (suffix (G.active m) l) x := by
  let B := suffix (G.active m) l
  let q (j : ℕ) := G.qBits (fourthCap j)
  have hc (j : B) (_ : j ∈ univ) :
      (2:ℝ)^(-3*q j.val) ≤ (G.catalog σ).M j.val (x j) := by
    have hz := ticket_price (G.atLevel j.val) (σ := σ) (x j)
    rw [hσ] at hz
    exact hz
  apply le_trans _ (prod_le_prod (fun _ _ => by positivity) hc)
  rw [← rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← mul_sum,Finset.sum_coe_sort B q]
  have hq : ∑ j ∈ B, q j ≤ ((m-l:ℕ):ℝ)/100 := G.suffix_hundredth h hl
  linarith [Nat.cast_nonneg (α:=ℝ) (m-l)]

theorem masses (h : Smooth s c m) (hl : l ∈ G.active m) (hσ : Fintype.card σ = s)
    (x : (G.catalog σ).Pick (suffix (G.active m) l)) :
    (G.catalog σ).mass (suffix (G.active m) l) x ≤ (2:ℝ)^(((m-l:ℕ):ℝ)/20) := by
  let B := suffix (G.active m) l
  let n := fourthCap m
  have hb : B.card ≤ n := G.suffix_count m l
  have hn : 1 ≤ n := by have : 128 ≤ n := h.cap_big; omega
  have hc (j : B) (_ : j ∈ univ) :
      ((G.catalog σ).test j.val (x j)).mass ≤ (2:ℝ)^(massRate s*n) := by
    have hj := (mem_filter.mp j.property).1
    have hq := G.q_bound h hj
    have hQ : ((G.atLevel j.val).Q:ℝ) ≤ (2:ℝ)^m := by
      apply hq.trans
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      have h₁ : ((m-j.val:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m j.val
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    have hp : (G.atLevel j.val).P ≤ 2^m :=
      (G.atLevel j.val).P_le_Q.trans (by exact_mod_cast hQ)
    have hz := ticket_mass (G.atLevel j.val) (σ := σ) hp (x j)
    rw [hσ] at hz
    exact hz.trans (mass_bits n hn h.exp s)
  apply (prod_le_prod (fun _ _ => Test.mass_nonneg _) hc).trans
  rw [prod_const,card_univ,Fintype.card_coe,← pow_mul,← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)

  have hm : 20*(massRate s:ℝ) ≤ margin s := by
    unfold margin massRate
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  have he : (n:ℝ)*(B.card:ℝ) ≤ slack m := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)).trans
    rw [← sq]
    exact h.cap_square
  have h₁ := mul_le_mul hm he (by positivity) (zero_le_one.trans (margin_one s))
  rw [Nat.cast_mul,Nat.cast_mul]
  linarith [G.active_gap hl]

omit [DecidableEq σ] in
theorem high (h : Smooth s c m) (hl : l ∈ G.active m) (hσ : Fintype.card σ = s) :
    m ≤ 2*(m-l) ∨ (modulusCap m:ℝ) *
      (∑ j ∈ suffix (G.active m) l, (Fintype.card (Coord σ):ℝ)/(2:ℝ)^j) ≤ 1/2 := by
  by_cases hb : m ≤ 2*(m-l)
  · exact Or.inl hb
  right
  let B := suffix (G.active m) l
  let n := fourthCap m
  have hc : Fintype.card (Coord σ) ≤ m := by
    change Fintype.card (σ ⊕ σ × σ) ≤ m
    rw [Fintype.card_sum,Fintype.card_prod,hσ]
    have hh := h.rich
    have := h.cap_linear
    omega

  have he : B.card ≤ m :=
    (G.suffix_count m l).trans (by have := h.cap_linear; omega)
  have hs : (∑ j ∈ B, (Fintype.card (Coord σ):ℝ)/(2:ℝ)^j) ≤
      (m:ℝ)*((m:ℝ)/(2:ℝ)^l) := by
    calc
      _ ≤ ∑ _ ∈ B, (m:ℝ)/(2:ℝ)^l := by
        apply sum_le_sum
        intro j hj
        exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hc) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hj).2)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)
  apply (mul_le_mul (modulus_le m) hs (sum_nonneg fun _ _ => by positivity)
    (by positivity)).trans
  have hn : (m:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast h.exp
  have hm : (m:ℝ)*((m:ℝ)/(2:ℝ)^l) ≤ (2:ℝ)^n*((2:ℝ)^n/(2:ℝ)^l) :=
    mul_le_mul hn (div_le_div_of_nonneg_right hn (by positivity)) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)^((m:ℝ)/100))).trans
  rw [← rpow_natCast,← rpow_natCast,← rpow_sub (by norm_num),← rpow_add (by norm_num),
    ← rpow_add (by norm_num),show (1:ℝ)/2 = 2^(-(1:ℝ)) by rw [rpow_neg_one,one_div]]

  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have hlm := G.active_below hl
  have hz : (m:ℝ) ≤ 2*l := by exact_mod_cast (show m ≤ 2*l by omega)
  have hm₁ : 16*(n:ℝ) ≤ m := by exact_mod_cast h.cap_linear
  have hm₂ : 128 ≤ (m:ℝ) := by exact_mod_cast h.large
  linarith

theorem valid (h : Smooth s c m) (hσ : Fintype.card σ = s) :
    (G.catalog σ).Valid (G.active m) m (modulusCap m) where
  cap := modulus_le m
  below _ := G.active_below
  range _ := G.active_range
  resolution i _ := by
    rintro (j|j)
    · exact ⟨(G.atLevel i).qpos,le_rfl⟩
    · exact ⟨(G.atLevel i).ppos,(G.atLevel i).P_le_Q⟩
  qpos i _ := (G.atLevel i).qpos
  qbound _ hl := G.q_bound h hl
  degree l _ := ticket_degree (G.atLevel l)
  mpos l _ := ticket_pos (G.atLevel l)
  mean l _ := ticket_mean (G.atLevel l) (G.regular _).fourth
  count _ hl := G.choices h hl hσ
  masses _ hl := G.masses h hl hσ
  prices _ hl := G.prices h hl hσ
  high _ hl := G.high h hl hσ

end Schedule

#print axioms Fourier.ticket_card
#print axioms Fourier.ticket_price
#print axioms Schedule.valid

end
end MatrixLabel
