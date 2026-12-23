import SumsetModeratePrices

/-!
# Low-activity levels of the original candidate

The empty persistent factor leaves the original mask unchanged.
Group all selected ideals with active mass at most d/8 using
windows of length exactly d. The same simultaneous estimate as
for products applies, with a single persistent assignment.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace SumsetModerate.Setting

private def trivialFactor : Candidate where
  carrier := Fin 0
  weight := fun _ => 1
  positive := fun _ => by decide
  shift := 0

private theorem trivial_spec : trivialFactor.size = 1 ∧ supp trivialFactor = {0} := by
  letI : IsEmpty trivialFactor.carrier := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨hi,hs⟩ := WeightedPoset.empty_support trivialFactor.weight
  simp [Candidate.size,hi,supp,hs]

private theorem trivial_mask (T : Finset ℤ) : maskSum T (supp trivialFactor) = T := by
  ext x
  simp [mem_maskSum,trivial_spec.2]

variable (s : Setting)

def lowRows := (WeightedPoset.ideals s.H.carrier).filter fun J =>
  8 * activeMass s.H J ≤ s.d

def highRows := (WeightedPoset.ideals s.H.carrier).filter fun J =>
  s.d < 8 * activeMass s.H J

theorem split_rows : s.H.size = s.lowRows.card+s.highRows.card := by
  unfold lowRows highRows Candidate.size
  simpa only [not_le] using (filter_card_add_filter_neg_card_eq_card
    (s := WeightedPoset.ideals s.H.carrier) (fun J => 8*activeMass s.H J ≤ s.d)).symm

theorem low_count : (s.lowRows.card : ℝ) ≤ s.p.low*s.cost*s.I.n := by
  have ht := trivial_spec
  have hd := s.event.scale
  let G : Grid := ⟨fullWindow s.H, s.d, s.d, hd, Nat.succ_pos _⟩
  have hc : SupportCap trivialFactor s.d := by
    constructor
    · rw [ht.1,Nat.cast_one]
      exact Real.one_le_rpow s.di (by norm_num)
    intro x hx
    rw [ht.2,mem_singleton] at hx
    rw [hx]
    exact Int.natCast_nonneg _
  have h₁ : (s.d : ℝ)^(0.09 : ℝ) ≤ s.d := by
    simpa using Real.rpow_le_rpow_of_exponent_le s.di (by norm_num : (0.09 : ℝ) ≤ 1)
  have h₂ : s.d ≤ s.d^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ s.dpos
  have hsel : Projected s.P s.T s.S.b s.w s.I s.a s.d trivialFactor s.H G s.lowRows := by
    refine ⟨s.event,hc,by rw [trivial_mask]; exact s.fits,rfl,le_rfl,h₁,h₂,
      filter_subset _ _,?_⟩
    intro J hj
    have := (mem_filter.mp hj).2
    change activeMass s.H J ≤ s.d/2
    omega
  have hmean (W : Window) (hnear : Near W s.I s.d) (hl : G.pad ≤ W.n) (hu : W.n ≤ G.limit) :
      ((1 : ℕ) : ℝ)*W.mean s.P (maskSum s.T (supp trivialFactor)) s.S.b ≤
        s.cost*W.n*(2*s.p.C*s.S.θ.c1) := by
    rw [trivial_mask,Nat.cast_one,one_mul]
    apply (s.short_bound hnear hu).trans_eq
    rw [show W.n = s.d from le_antisymm hu hl]
    ring
  have hb := hsel.count (M := s.lowRows.card) (N := 1) (by simp) ht.1.ge
    s.price s.p.short_nonneg hmean
  apply hb.trans
  have hp := s.cost_pos
  have hlen : (fullWindow s.H).n ≤ s.I.n := mass_lt_length s.fits
  have hh : ((fullWindow s.H).n : ℝ)+G.pad ≤ 2*s.I.n := by
    have := s.long
    exact_mod_cast (show (fullWindow s.H).n+s.d ≤ 2*s.I.n by omega)
  have hpos := add_nonneg s.p.short_nonneg (error_nonneg s.d)
  have hle := add_le_add (le_refl (2*s.p.C*s.S.θ.c1)) (error_one s)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 6*s.cost))
    hle hpos (by positivity)).trans_eq
  unfold Constants.low
  ring

#print axioms split_rows
#print axioms low_count
end SumsetModerate.Setting
