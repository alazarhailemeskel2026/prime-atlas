import SumsetModeratePrices
import SumsetModerateCertificate
import ModerateCell

/-!
# Counting a product on an actual primary cell

The lower length is y/(4Ψ), where y is the primary or secondary
weight scale. The upper length uses κg(k+m) in both cases. Given
the assignment saving, padding and active projections, we obtain
the terminal price used by the cell charge estimates. A separate
bound counts low-activity central projections using the original
cell's isolated translates and loss estimate.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace SumsetModerate.Setting

variable {s : Setting} {D V : Finset (Finset s.H.carrier)} {c : Cell s.H.carrier}
    {g m b y u n : ℕ} {B R F Q : Finset s.H.carrier} {x : ℝ}

private def grid (H : Candidate) (k r : ℕ) (hk : 2 ≤ k) : Grid :=
  ⟨fullWindow H,k,r,hk,Nat.succ_pos _⟩

theorem band_size (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b) :
    m ≤ s.d ∧ 2 ≤ g ∧ (s.d : ℝ)^(0.09 : ℝ) ≤ g := by
  obtain ⟨I,hi⟩ := hv.nonempty
  have hc := active_cap (s := s) I.card_le_univ (Cell.H_active (hv.level _ hi))
  have hs := (s.sizes c.H)
  have hm := hv.toCluster.row_le.trans ((Nat.le_of_succ_le hs.1).trans hs.2.2)
  have hp : 0 < J c.H := hv.many.trans_le hm
  have hu : (J c.H : ℝ) ≤ s.d := by
    apply hc.size.trans
    simpa using Real.rpow_le_rpow_of_exponent_le s.di
      (by norm_num : (1/10^10 : ℝ) ≤ 1)
  have hscale := pad_scale (s := s) (h := J c.H) (u := 1) hc.size
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne'))
    (primary_growth hv.eligible hm hp)
  rw [Nat.cast_one,mul_one] at hscale
  have h₁ := Real.one_le_rpow s.di (by norm_num : (0 : ℝ) ≤ 0.9)
  have h₂ := Real.rpow_le_rpow_of_exponent_le s.di (by norm_num : (0.09 : ℝ) ≤ 0.9)
  have hlarge : (2 : ℝ) ≤ g := by linarith only [h₁,hscale]
  exact ⟨hm.trans (by exact_mod_cast hu),by exact_mod_cast hlarge,
    by linarith only [h₁,h₂,hscale]⟩

theorem count_product (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (h : Chosen s.H B R F Q D) (hsub : D ⊆ V) (hf : c.H ⊆ F) (hq : Q ⊆ c.Q)
    (hpad : Padding s g (s.enlarged F).card y u)
    (hn : n ≤ J F) (hcount : D.card ≤ n*(projected Q D).card)
    (hs : Saved s.T (persistent s.H F) s.k n)
    (hx : decay (pieceRate s.S.θ) (s.enlarged F).card ≤ x) :
    (D.card : ℝ) ≤ s.p.terminal*s.cost*
      (((y/(4*u) : ℕ) : ℝ)+1+WeightedPoset.mass s.H.weight Q)*(x+error s.d) := by
  obtain ⟨hm,hg,_⟩ := band_size hv
  have hB := s.limit_lower g m
  let G := grid (moving s.H B Q) (s.limit g m) (y/(4*u)) (hg.trans hB)
  have hj : Projected s.P s.T s.S.b s.w s.I s.a s.d (persistent s.H F)
      (moving s.H B Q) G (projected Q D) := by
    apply projected_product (s := s) h rfl (hpad.upper.trans hB) hpad.lower
      (limit_upper hv.le hm)
    exact fun _ hi => light_limit (Cells.light hv h hsub hq hi)
  obtain ⟨X,hX,hsep,hN⟩ := separated_points hv hf
  have hc := piece_count hj s.bounds s.run s.kpos s.p.Cpos.le s.p.Lpos.le
    padCost_pos.le s.p.small s.p.sep (s.mean_bound (chosen_cap h))
    hX hsep hN hpad.loss hn hs hcount s.price
  have he : (((fullWindow (moving s.H B Q)).n : ℝ)+G.pad) =
      ((y/(4*u) : ℕ) : ℝ)+1+WeightedPoset.mass s.H.weight Q := by
    rw [full_moving, Nat.cast_add,Nat.cast_one]
    change (_ : ℝ)+((y/(4*u) : ℕ) : ℝ) = _
    ring
  rw [he] at hc
  exact hc.trans (s.terminal_price (by positivity) hx)

theorem count_low_pool (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hb : PoolBound s c g b) (hd : D ⊆ c.central) (hsub : D ⊆ V)
    (hl : ∀ I ∈ D, 8*activeMass (moving s.H c.base c.Q₀) (piece c.Q₀ I) ≤ g) :
    (D.card : ℝ) ≤ s.p.central*s.cost*((g : ℝ)+WeightedPoset.mass s.H.weight c.Q)*
      (decay (terminalRate s.S.θ) b+poolError s.d) := by
  by_cases hn : D.Nonempty
  · have h := Cells.central_choice (H := s.H) hd (fun I hi => hv.level I (hsub hi)) hn
    obtain ⟨_,hg,hg'⟩ := band_size hv
    let G := grid (moving s.H c.base c.Q₀) g g hg
    have hu := hv.le.trans (show s.d ≤ s.d^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ s.dpos)
    have hj : Projected s.P s.T s.S.b s.w s.I s.a s.d (persistent s.H c.H)
        (moving s.H c.base c.Q₀) G (projected c.Q₀ D) := by
      apply projected_product (s := s) h rfl le_rfl hg' hu
      intro I hi
      have := hl I hi
      change activeMass (moving s.H c.base c.Q₀) (piece c.Q₀ I) ≤ g/2
      omega
    obtain ⟨X,hX,hK⟩ := hb.isolated
    have hc := pool_count hj s.bounds s.run s.kpos s.p.Cpos.le s.p.Lpos.le s.p.iso
      (s.mean_bound (chosen_cap h)) hX hK hb.price h.count s.price
    have hlen : ((fullWindow (moving s.H c.base c.Q₀)).n : ℝ)+G.pad ≤
        2*((g : ℝ)+WeightedPoset.mass s.H.weight c.Q) := by
      have hh := WeightedPoset.mass_mono s.H.weight c.Q₀_subset
      rw [full_moving]
      exact_mod_cast (show WeightedPoset.mass s.H.weight c.Q₀+1+g ≤
        2*(g+WeightedPoset.mass s.H.weight c.Q) by omega)
    exact hc.trans (s.central_price (by positivity) hlen b)
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  have := s.p.central_nonneg
  have := s.cost_pos
  have := decay_pos (terminalRate s.S.θ) b
  have := poolError_nonneg s.d
  positivity

#print axioms band_size
#print axioms count_product
#print axioms count_low_pool
end SumsetModerate.Setting
