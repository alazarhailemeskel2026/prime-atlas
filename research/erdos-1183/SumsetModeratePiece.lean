import SumsetModerateWindowCount
import SumsetModeratePieceCost
import SumsetModerateSeparation

/-!
# Projected product estimate with exponential saving

For a product with a projected family of moving ideals, the bound
is uniform in the number of persistent assignments and the grid.
It assumes the simultaneous event, a clean reference interval,
the elementary finite test bounds, sufficient separated shifts,
and the stated padding and assignment alternatives. The constants
are independent of the support, selection and test intervals.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace SumsetModerate

variable {S : DefectSystem} {P : Profile} {T X : Finset ℤ} {a : ℤ} {d k M N n m : ℕ}
  {I J : Window} {w : Signs} {H Q : Candidate} {G : Grid} {θ : Params}
  {D : Finset (Finset Q.carrier)} {B C L κ : ℝ}

/-- The finite tests and reference data for the clean mean estimate. -/
structure Reference (S : DefectSystem) (P : Profile) (T : Finset ℤ)
    (I : Window) (a : ℤ) (d k M : ℕ) (H : Candidate) : Prop where
  enough : 1 ≤ S.A
  bounds : InBounds S.θ P
  run : Run T k a d
  large : 10*M^2 + 10 ≤ k
  length : k ≤ d
  scale : 2*(4*M)^2 ≤ d
  support : SupportCap H d
  box : (k+H.size)*(M*d) ≤ 2*S.R+1
  clean : ∃ Λ, Nat.clog 2 d ∈ Λ ∧ S.CleanOn Λ d (I.l+a) I.n P
  positive : 0 < I.n
  span : I.n ≤ d^41

def MeanBound (S : DefectSystem) (P : Profile) (T : Finset ℤ)
    (I : Window) (d k : ℕ) (H : Candidate) (L : ℝ) : Prop :=
  ∀ J : Window, Near J I d →
    (H.size : ℝ) * ∑ x ∈ J.points, maskProduct P (maskSum T (supp H)) S.b x ≤
      L * (J.n * max 1 ((d : ℝ)/J.n)) *
        (2 : ℝ)^(-(k : ℝ) - xi S.θ * excess T H k/5)

theorem mean_uniform (θ : Params) (M : ℕ) (hM : 32 ≤ xi θ*M) :
    ∃ L : ℝ, 0 < L ∧ ∀ S : DefectSystem, S.θ = θ → ∀ P T I a d k H,
      Reference S P T I a d k M H → MeanBound S P T I d k H L := by
  obtain ⟨L,hL,h⟩ := mean_cost θ M hM
  refine ⟨L,hL,?_⟩
  intro S hθ P T I a d k H r J hj
  subst θ
  obtain ⟨Λ, hΛ, hc⟩ := r.clean
  exact h S rfl r.enough P r.bounds T H a d k I J Λ r.run r.large r.length r.scale
    r.support.size r.support.span hΛ r.box hc r.positive r.span hj

def Padded (d r Z : ℕ) (κ B : ℝ) : Prop :=
  max 1 ((d : ℝ)/r) ≤ B*(1+(Z : ℝ))^6*(2 : ℝ)^(8*κ*Z)

def Saved (T : Finset ℤ) (H : Candidate) (k n : ℕ) : Prop :=
  ((maskSum T (supp H)).card : ℝ) ≤ 100000000*excess T H k ∨
    (n : ℝ) ≤ H.size*(2 : ℝ)^(-(8/1000 : ℝ)*(maskSum T (supp H)).card)

theorem Padded.mono {r s Z : ℕ} (h : Padded d r Z κ B)
    (hr : 0 < r) (hs : r ≤ s) : Padded d s Z κ B :=
  (max_le_max le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg d)
    (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hs))).trans h

def pieceFactor (θ : Params) (C L B : ℝ) := C*L*B*series (pieceRate θ)^3

theorem pieceFactor_nonneg (θ : Params) (hc : 0 ≤ C) (hl : 0 ≤ L) (hb : 0 ≤ B) :
    0 ≤ pieceFactor θ C L B := by
  have := series_nonneg (pieceRate θ)
  unfold pieceFactor
  positivity

theorem piece_mean (hp : InBounds S.θ P) (ht : Run T k a d) (hk : 0 < k)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hb : 0 ≤ B) (hκ : κ ≤ xi S.θ / 10^14)
    (he : SeparatedEstimate S.θ N C) (hm : MeanBound S P T I d k H L)
    (hx : X ⊆ maskSum T (supp H)) (hs : Separated X J.n) (hx' : N ≤ X.card)
    (hj : Near J I d) (hr : Padded d J.n (maskSum T (supp H)).card κ B)
    (hn : n ≤ H.size) (hcase : Saved T H k n) :
    (n : ℝ)*J.mean P (maskSum T (supp H)) S.b ≤ progCost S.θ k T.card*J.n*
      (pieceFactor S.θ C L B * decay (pieceRate S.θ) (maskSum T (supp H)).card) := by
  have hpos : (0 : ℝ) < H.size := Nat.cast_pos.mpr
    (card_pos.mpr ⟨_,WeightedPoset.empty_ideal⟩)
  have hE := (excess_bound ht hk H).2
  rw [Nat.cast_sub ht.card] at hE
  have hprice := piece_price hκ ht.card hE hpos.le (Nat.cast_le.mpr hn)
    (Nat.cast_nonneg n) hcase hb hr
  have h₁ := he P hp S.b J _ _ hx hs hx'
  have h₂ := hm J hj
  let Z := (maskSum T (supp H)).card
  let p := ∑ x ∈ J.points, maskProduct P (maskSum T (supp H)) S.b x
  let A := (2 : ℝ)^(omegaRate S.θ * Z)
  let r := max 1 ((d : ℝ)/J.n)
  let t := (2 : ℝ)^(-(k : ℝ)-xi S.θ*excess T H k/5)
  have hA : 0 < A := by unfold A; positivity
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ (H.size : ℝ)*((n : ℝ)*(C*A*p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) hpos.le
    _ = (n : ℝ)*C*A*((H.size : ℝ)*p) := by ring
    _ ≤ (n : ℝ)*C*A*(L*(J.n*r)*t) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = C*L*J.n*((n : ℝ)*A*r*t) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hprice (by positivity : 0 ≤ C*L*J.n)).trans_eq
      unfold pieceFactor
      ring

/-- The product estimate with the factor 6 from the grid. The
number m of assigned ideals is at most n times the projection size. -/
theorem piece_count (h : Projected P T S.b w I a d H Q G D)
    (hp : InBounds S.θ P) (ht : Run T k a d) (hk : 0 < k)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hb : 0 ≤ B) (hκ : κ ≤ xi S.θ / 10^14)
    (he : SeparatedEstimate S.θ N C) (hm : MeanBound S P T I d k H L)
    (hx : X ⊆ maskSum T (supp H)) (hs : Separated X G.limit) (hx' : N ≤ X.card)
    (hr : Padded d G.pad (maskSum T (supp H)).card κ B)
    (hn : n ≤ H.size) (hcase : Saved T H k n) (hm' : m ≤ n * D.card)
    (hw : (d : ℝ)^(-0.001 : ℝ) ≤ progCost S.θ k T.card) :
    (m : ℝ) ≤ 6*progCost S.θ k T.card * (((fullWindow Q).n : ℝ)+G.pad) *
      (pieceFactor S.θ C L B * decay (pieceRate S.θ) (maskSum T (supp H)).card +
        (d : ℝ)^(-0.008 : ℝ)) := by
  apply h.count hm' hn hw (mul_nonneg (pieceFactor_nonneg S.θ hc hl hb) (decay_pos _ _).le)
  intro J hnear h₁ h₂
  have hs' : Separated X J.n := by
    intro x hx y hy hlt
    exact (add_le_add le_rfl (Int.ofNat_le.mpr h₂)).trans (hs x hx y hy hlt)
  have hd : 0 < d := by have := h.event.scale; omega
  have hr' : 0 < G.pad := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h.lower)
  exact piece_mean hp ht hk hc hl hb hκ he hm hx hs' hx' hnear (hr.mono hr' h₁) hn hcase

#print axioms mean_uniform
#print axioms piece_mean
#print axioms piece_count
end SumsetModerate
