import SumsetModeratePiece
import SumsetModeratePadding
import MaskBandModerateData

/-!
# The directly counted portion of a central pool

The hypotheses are the isolation of the pooled mask on the grid
and the quantitative loss estimate controlling d/r and the number
j of higher-band atoms by 1+E. The resulting saving is exponential
in j, with the same exponent as in the terminal product bound.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {S : DefectSystem} {P : Profile} {T X : Finset ℤ} {a : ℤ} {d k K m j s : ℕ}
  {I J : Window} {w : Signs} {H Q : Candidate} {G : Grid} {θ : Params}
  {D : Finset (Finset Q.carrier)} {C L r E : ℝ}

def poolPrice (θ : Params) :=
  80*series (pieceRate θ)*(2 : ℝ)^(xi θ)

/-- Round E upward to use the same geometric series as in the
terminal price. The two powers absorb d/r and retain the saving in j. -/
theorem pool_price (hk : k ≤ s) (hb : (s : ℝ)-k ≤ E)
    (hr : 0 ≤ r) (hloss : r+j ≤ 80*(1+E)) :
    r * (2 : ℝ)^(-(k : ℝ)-xi θ*E/5) ≤
      poolPrice θ * progCost θ k s * decay (pieceRate θ) j := by
  have he := (sub_nonneg.mpr (Nat.cast_le.mpr hk)).trans hb
  let n := ⌈E⌉₊
  have hn : E ≤ n := Nat.le_ceil E
  have hn' : (n : ℝ) ≤ E+1 := (Nat.ceil_lt_add_one he).le
  have hh : r ≤ 80*((n : ℝ)+1)^2 := by
    linarith only [hloss, hn, Nat.cast_nonneg (α := ℝ) j, sq_nonneg (n : ℝ), he]
  have hx := xi_pos θ
  have h₁ := mul_le_mul_of_nonneg_left hb hx.le
  have h₂ := mul_le_mul_of_nonneg_left hloss hx.le
  have h₃ := mul_le_mul_of_nonneg_left hn' hx.le
  have hp : (2 : ℝ)^(-(k : ℝ)-xi θ*E/5) ≤
      (2 : ℝ)^(xi θ) * progCost θ k s * decay (pieceRate θ) n * decay (pieceRate θ) j := by
    unfold progCost decay pieceRate rho
    repeat rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [h₁,h₂,h₃,hx,mul_nonneg hx.le he,mul_nonneg hx.le hr]
  have henv := envelope_sum (pieceRate_pos θ) {n}
  rw [sum_singleton] at henv
  have hc := mul_le_mul_of_nonneg_right hh (decay_pos (pieceRate θ) n).le
  rw [mul_assoc] at hc
  have hs : r*decay (pieceRate θ) n ≤ 80*series (pieceRate θ) :=
    hc.trans (mul_le_mul_of_nonneg_left henv (by norm_num))
  have hw : 0 < progCost θ k s := by unfold progCost; positivity
  have hd := decay_pos (pieceRate θ) j
  apply (mul_le_mul_of_nonneg_left hp hr).trans
  apply le_trans _ (show 80*series (pieceRate θ) *
      ((2 : ℝ)^(xi θ)*progCost θ k s*decay (pieceRate θ) j) =
      poolPrice θ * progCost θ k s * decay (pieceRate θ) j by unfold poolPrice; ring).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity))
  exact le_of_eq (by ring)

theorem pool_mean (hp : InBounds S.θ P) (ht : Run T k a d) (hk : 0 < k)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (he : IsolatedEstimate S.θ K C)
    (hm : MeanBound S P T I d k H L)
    (hs : Isolated X (maskSum T (supp H)) J.n) (hx : K ≤ X.card)
    (hj : Near J I d) (hr : max 1 ((d : ℝ)/J.n) + j ≤ 80*(1+excess T H k)) :
    (H.size : ℝ)*J.mean P (maskSum T (supp H)) S.b ≤ progCost S.θ k T.card*J.n*
      (C*L*poolPrice S.θ*decay (pieceRate S.θ) j) := by
  have hE := (excess_bound ht hk H).2
  rw [Nat.cast_sub ht.card] at hE
  have hprice := pool_price (θ := S.θ) ht.card hE (zero_le_one.trans (le_max_left _ _)) hr
  have h₁ := he P hp S.b J _ _ hs hx
  have h₂ := hm J hj
  apply (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h₂ hc).trans
  calc
    _ = C*L*J.n*(max 1 ((d : ℝ)/J.n)* (2 : ℝ)^(-(k : ℝ)-xi S.θ*excess T H k/5)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hprice
      (by positivity : 0 ≤ C*L*J.n)).trans_eq (by ring)

theorem pool_count (h : Projected P T S.b w I a d H Q G D)
    (hp : InBounds S.θ P) (ht : Run T k a d) (hk : 0 < k)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (he : IsolatedEstimate S.θ K C)
    (hm : MeanBound S P T I d k H L)
    (hs : Isolated X (maskSum T (supp H)) G.limit) (hx : K ≤ X.card)
    (hr : max 1 ((d : ℝ)/G.pad) + j ≤ 80*(1+excess T H k))
    (hm' : m ≤ H.size * D.card)
    (hw : (d : ℝ)^(-0.001 : ℝ) ≤ progCost S.θ k T.card) :
    (m : ℝ) ≤ 6*progCost S.θ k T.card * (((fullWindow Q).n : ℝ)+G.pad) *
      (C*L*poolPrice S.θ*decay (pieceRate S.θ) j + (d : ℝ)^(-0.008 : ℝ)) := by
  have hc' : 0 ≤ poolPrice S.θ := by
    have := series_nonneg (pieceRate S.θ)
    unfold poolPrice
    positivity
  have hd := decay_pos (pieceRate S.θ) j
  apply h.count hm' le_rfl hw (by positivity)
  intro J hnear h₁ h₂
  have hs' : Isolated X (maskSum T (supp H)) J.n := by
    refine ⟨hs.1, ?_⟩
    intro x hx y hy hne
    have hstep := Int.ofNat_le.mpr h₂
    exact (hs.2 x hx y hy hne).imp (fun h => (add_le_add le_rfl hstep).trans h)
      (fun h => (add_le_add le_rfl hstep).trans h)
  have hp' : 0 < d := by have := h.event.scale; omega
  have hr' : (0 : ℝ) < G.pad := lt_of_lt_of_le (by positivity) h.lower
  have hle := max_le_max (le_refl (1 : ℝ))
    (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hr' (Nat.cast_le.mpr h₁))
  exact pool_mean hp ht hk hc hl he hm hs' hx hnear ((add_le_add hle le_rfl).trans hr)

#print axioms pool_price
#print axioms pool_mean
#print axioms pool_count
end SumsetModerate

/-!
## Uniform coefficients for the projected counts

A single terminal coefficient works both for a primary row and
for a secondary row. Half of the exponential saving pays for
the higher rows at each of the two scales. The pooled low-activity
count absorbs the additional rank in 1+a(Q₀) into the padding.
-/

namespace SumsetModerate

def terminalRate (θ : Params) := pieceRate θ/2

theorem terminalRate_pos (θ : Params) : 0 < terminalRate θ := half_pos (pieceRate_pos θ)

def error (d : ℕ) := (d : ℝ)^(-0.008 : ℝ)
def poolError (d : ℕ) := (d : ℝ)^(-0.007 : ℝ)

theorem error_nonneg (d : ℕ) : 0 ≤ error d := by unfold error; positivity
theorem poolError_nonneg (d : ℕ) : 0 ≤ poolError d := by unfold poolError; positivity

theorem error_le (s : Setting) : error s.d ≤ poolError s.d :=
  Real.rpow_le_rpow_of_exponent_le s.di (by norm_num)

theorem error_one (s : Setting) : error s.d ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos s.di (by norm_num)

variable {θ : Params} {b b' Z : ℕ}

theorem split_price (θ : Params) (hb : b ≤ Z) (hb' : b' ≤ Z) :
    decay (pieceRate θ) Z ≤ decay (terminalRate θ) b * decay (terminalRate θ) b' := by
  have h : (b : ℝ)+b' ≤ 2*Z := by exact_mod_cast (show b+b' ≤ 2*Z by omega)
  unfold terminalRate decay
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h (pieceRate_pos θ).le]

theorem single_price (θ : Params) (hb : b ≤ Z) :
    decay (pieceRate θ) Z ≤ decay (terminalRate θ) b := by
  simpa [decay] using split_price θ hb (Nat.zero_le Z)

namespace Constants
variable (p : Constants θ)

def terminal := 6*(pieceFactor θ p.C p.L padCost+1)
def central := 12*(p.C*p.L*poolPrice θ+1)
def low := 12*(2*p.C*θ.c1+1)
def pooled := p.central + 2*p.terminal*Bands.chargeFactor 1 (terminalRate θ)
def primary := 2*p.terminal + p.pooled
def total := p.low + p.primary*Bands.chargeFactor p.r (terminalRate θ)

theorem piece_nonneg : 0 ≤ pieceFactor θ p.C p.L padCost :=
  pieceFactor_nonneg θ p.Cpos.le p.Lpos.le padCost_pos.le

theorem center_nonneg : 0 ≤ p.C*p.L*poolPrice θ := by
  have := p.Cpos
  have := p.Lpos
  have := series_nonneg (pieceRate θ)
  unfold poolPrice
  positivity

theorem short_nonneg : 0 ≤ 2*p.C*θ.c1 := by
  have := p.Cpos
  have := zero_lt_one.trans_le θ.c1_min
  positivity

theorem terminal_nonneg : 0 ≤ p.terminal := by
  have := p.piece_nonneg
  unfold terminal
  positivity

theorem central_nonneg : 0 ≤ p.central := by
  have := p.center_nonneg
  unfold central
  positivity

theorem low_nonneg : 0 ≤ p.low := by
  have := p.short_nonneg
  unfold low
  positivity

theorem pooled_nonneg : 0 ≤ p.pooled :=
  add_nonneg p.central_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.terminal_nonneg)
    (Bands.chargeFactor_nonneg _ _))

theorem primary_nonneg : 0 ≤ p.primary :=
  add_nonneg (mul_nonneg (by norm_num) p.terminal_nonneg) p.pooled_nonneg

theorem total_nonneg : 0 ≤ p.total :=
  add_nonneg p.low_nonneg
    (mul_nonneg p.primary_nonneg (Bands.chargeFactor_nonneg _ _))

theorem total_eq {θ' : Params} (q : Constants θ') (ht : θ = θ') (hp : HEq p q) :
    p.total = q.total := by
  subst θ'
  rw [eq_of_heq hp]

end Constants

theorem add_price {C z x e u : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z) (hx : z ≤ x)
    (hu : 0 ≤ u) (he : e ≤ u) : C*z+e ≤ (C+1)*(x+u) := by
  have hp := mul_le_mul_of_nonneg_left hx hc
  linarith only [hp,hz,hx,he,mul_nonneg hc hu]

namespace Setting
variable (s : Setting)

theorem terminal_price {l x : ℝ} (hl : 0 ≤ l) (hx : decay (pieceRate s.S.θ) Z ≤ x) :
    6*s.cost*l*(pieceFactor s.S.θ s.p.C s.p.L padCost*decay (pieceRate s.S.θ) Z+error s.d) ≤
      s.p.terminal*s.cost*l*(x+error s.d) := by
  have hf := s.cost_pos
  have h := add_price s.p.piece_nonneg (decay_pos _ Z).le hx (error_nonneg s.d) le_rfl
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6*s.cost*l)).trans_eq
  unfold Constants.terminal
  ring

theorem central_price {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ 2*u) (b : ℕ) :
    6*s.cost*l*(s.p.C*s.p.L*poolPrice s.S.θ*decay (pieceRate s.S.θ) b+error s.d) ≤
      s.p.central*s.cost*u*(decay (terminalRate s.S.θ) b+poolError s.d) := by
  have hf := s.cost_pos
  have h := add_price s.p.center_nonneg (decay_pos _ b).le (single_price s.S.θ le_rfl)
    (poolError_nonneg s.d) (error_le s)
  have h₁ := mul_nonneg (by positivity : 0 ≤ 6*s.cost) hl
  have h₂ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 6*s.cost)
  have h₃ := add_nonneg (mul_nonneg s.p.center_nonneg (decay_pos (pieceRate s.S.θ) b).le) (error_nonneg s.d)
  apply (mul_le_mul h₂ h h₃ (h₁.trans h₂)).trans_eq
  unfold Constants.central
  ring

end Setting

#print axioms split_price
#print axioms Constants.total_nonneg
#print axioms Setting.terminal_price
#print axioms Setting.central_price
end SumsetModerate
