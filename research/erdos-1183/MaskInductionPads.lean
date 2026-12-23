import MaskInductionLoss
import MaskInductionSchedule
import MaskInductionSpacing
import MaskBandCells
import MaskBandPadding

/-!
# The padding cost at the stopping band

The floor in the terminal padding and the path cost of the actual
leaf are accounted for. The high-band count and the free support are
bounded using the equal-weight class. A critical factor with narrow
span, a noncritical one, and the early stop are paid with the full
number of persistent ideals. The other critical case uses an explicit
restricted count in place of that multiplier.
-/

set_option autoImplicit false
open Finset LevelProduct PilotTransfer Real
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {d t i k j₀ : ℕ} {κ : ℝ} {B : Cells H d} {S : Finset ℕ}
    {R : Selection B S} {p : ℕ → MaskInduction.Factor} {θ : Params} {c : Scale}
    {F : MaskInduction.Factor}

theorem Factor.narrow_run {g : ℕ} (hc : Band.Critical c F)
    (hg : F.d * F.z^6 < g) :
    ∃ D : Finset ℤ, Narrow D g ∧
      ((supp F.H \ D).card:ℝ) ≤ 12 * deficit F.H := by
  let D := (range F.l).image fun i : ℕ => F.anchor + (i:ℤ) * F.d
  have h₁ : D ⊆ supp F.H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact F.run.2 i (mem_range.mp hi)
  have h₂ : F.l ≤ D.card := Run.card (k := F.l) (a := F.anchor) (d := F.d)
    ⟨F.run.1,fun i hi => mem_image_of_mem _ (mem_range.mpr hi)⟩
  refine ⟨D,?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have h₃ : j ≤ F.z^6 :=
      ((mem_range.mp hj).le.trans F.run.card).trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    have h₄ : (j:ℤ)*F.d < (g:ℤ) := by
      have hh := (Nat.mul_le_mul_left F.d h₃).trans_lt hg
      rw [mul_comm] at hh
      exact_mod_cast hh
    linarith only [h₄,show 0 ≤ (i:ℤ)*F.d by positivity]
  obtain ⟨U,hu⟩ := hc.equal
  obtain ⟨a,ha⟩ := F.natural
  have h₃ := ha.2.2 _ _ _ hu.positive hu.progression
  have h₄ : ((U.card):ℝ) ≤ D.card := Nat.cast_le.mpr
    ((Nat.le_succ _).trans (h₃.trans h₂))
  have h₅ := hu.large
  rw [← Band.z_eq F, ← Band.deficit_eq F] at h₅
  rw [card_sdiff_of_subset h₁,Nat.cast_sub (card_le_card h₁)]
  change (F.z:ℝ) - D.card ≤ _
  linarith only [h₄,h₅]

theorem Selection.above_lt (hi : i ∈ S) (ha : F.H = persistent H (R.cell i).H) :
    R.above i < F.z :=
  lt_of_le_of_lt (card_le_card (R.higher_subset hi (R.cell i).lo_at)) (Band.cell_size ha).1

theorem Selection.above_le (hi : i ∈ S) (ha : F.H = persistent H (R.cell i).H)
    (hd : F.d < 2^(R.band i+1)) :
    (R.above i:ℝ) ≤ 1000 * deficit F.H := by
  rcases le_or_gt (F.z:ℝ) (1000 * deficit F.H) with h|h
  · exact (Nat.cast_le.mpr (Selection.above_lt hi ha).le).trans h
  obtain ⟨U,hu⟩ := Band.equal_of_small F (by linarith only [h,deficit_ge_one F.H])
  have hm := hu.large
  rw [← Band.z_eq F, ← Band.deficit_eq F] at hm
  have hx : ∃ U : Finset ↥(R.cell i).H, (F.z:ℝ)-12*deficit F.H ≤ U.card ∧
      ∀ x ∈ U, H.weight x.val = F.d := by
    have hc : ∃ U : Finset F.H.carrier, (F.z:ℝ)-12*deficit F.H ≤ U.card ∧
        ∀ x ∈ U, F.H.weight x = F.d := ⟨U,hm,hu.uniform⟩
    rw [ha] at hc ⊢
    exact hc
  obtain ⟨V,hv,hw⟩ := hx
  have hb : higher H (R.band i) (R.cell i).lo ⊆ (R.cell i).H \ spread V := by
    intro x hx
    refine mem_sdiff.mpr ⟨R.higher_subset hi (R.cell i).lo_at hx,?_⟩
    intro hno
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hno
    exact hd.not_ge ((mem_filter.mp hx).2.trans_eq (hw _ hy))
  have hu' : R.above i + V.card ≤ (R.cell i).H.card := by
    have hx := card_le_card hb
    rw [card_sdiff_of_subset (spread_subset V), spread_card] at hx
    have hy := card_le_card (spread_subset V)
    rw [spread_card] at hy
    unfold above
    omega
  have ht : (R.above i : ℝ) + V.card ≤ F.z :=
    by exact_mod_cast hu'.trans (Nat.le_of_succ_le (Band.cell_size ha).1)
  linarith only [ht,hv,deficit_ge_one F.H]

theorem floor_allowance {g q : ℕ} (hq : 0 < q) (hg : 0 < g/q) :
    g ≤ 2*(g/q)*q := by
  have h₁ := Nat.mod_lt g hq
  have h₂ := Nat.mod_add_div g q
  have h₃ := Nat.le_mul_of_pos_right q hg

  rw [mul_assoc,mul_comm (g/q) q]
  omega

theorem Selection.pad_from_free {u : ℝ}
    (hi : i ∈ S) (ht : (R.choice i).isSome = true)
    (ha : F.H = persistent H (R.cell i).H) (hp : 0 < R.pad i)
    (hf : 4 * ((Free (R.cell i).H (B.base (R.parent i)).H).card:ℝ) ≤ u) :
    (2:ℝ)^(R.band i) ≤ 2*R.pad i*((1+(F.z:ℝ))^4 * (2:ℝ)^u) := by
  cases e : R.choice i with
  | none => simp [e] at ht
  | some p =>
    have hq := ((B.partition _ (R.belongs _ hi)).route _ (R.some_mem hi e)).first_and_free
    have hp' : R.pad i = 2^(R.band i) / p.Ψ := by
      simp [pad,e,Cells.pad,band]
    have h₁ : 2^(R.band i) ≤ 2*R.pad i*p.Ψ := by
      rw [hp'] at hp ⊢
      exact floor_allowance (psi_pos _) hp
    have h₂ : R.cell i = p.cell := by simp [cell,e]
    have hs := Nat.le_of_succ_le (Band.cell_size ha).1
    rw [h₂] at hs hf
    let m := (Free p.cell.H (B.base (R.parent i)).H).card
    have hh : (LevelProduct.product p.path:ℝ) ≤ (1+(F.z:ℝ))*2^m := by
      have he : (LevelProduct.product p.path:ℝ) ≤ ((p.cell.H.card:ℝ)+1)*2^m := by exact_mod_cast hq
      rw [add_comm]
      exact he.trans (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hs) le_rfl)
        (by positivity))
    have h₃ : (p.Ψ:ℝ) ≤ (1+(F.z:ℝ))^4 * (2:ℝ)^u := by
      rw [Leaf.Ψ,psi,Nat.cast_pow]
      refine (pow_le_pow_left₀ (by positivity) hh 4).trans ?_
      rw [mul_pow,← Real.rpow_natCast (2:ℝ) m,
        ← rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      rw [mul_comm]
      exact hf
    exact le_trans (show (2:ℝ)^(R.band i) ≤ 2*R.pad i*p.Ψ by exact_mod_cast h₁)
      (mul_le_mul_of_nonneg_left h₃ (by positivity))

/-- Only the constraints on κ and K used in the summation argument. -/
structure Calibrated (θ : Params) (c : Scale) (κ : ℝ) : Prop where
  positive : 0 < κ
  small : κ ≤ xi θ / 10^14
  large : 2 ≤ c.K
  inv : 1 / (c.K:ℝ) ≤ κ

namespace Band

theorem Rule.inv (h : Rule H t c.K i) (hk : Calibrated θ c κ) :
    1 / (count H t i:ℝ) ≤ κ :=
  (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < c.K from
    (by decide : 0 < 2).trans_le hk.large)) (Nat.cast_le.mpr h.many)).trans hk.inv

theorem Stop.pad_pos (h : Stop R p c κ t k i j₀) : 0 < R.pad i :=
  Nat.cast_pos.mp ((Real.rpow_pos_of_pos (by positivity) _).trans_le h.pad)

theorem Stop.pad_weight (h : Stop R p c κ t k i j₀)
    (ha : (p i).H = persistent H (R.cell i).H)
    (hr : Rule H t c.K (R.band i)) (hl : Light H t d κ (R.band i))
    (hk : Calibrated θ c κ) :
    (2:ℝ)^(R.band i) ≤ 2*R.pad i*((1+((p i).z:ℝ))^4 * (2:ℝ)^(8*κ*(p i).z)) := by
  have hm : (WeightedPoset.mass H.weight
        (Free (R.cell i).H (B.base (R.parent i)).H):ℝ) ≤
      κ * ((2^(R.band i):ℕ):ℝ) * (tail H t (R.band i)).card := by
    push_cast
    exact free_mass h.mem h.level hl
  have he := free_card H.weight H.positive (B.base _).H_convex
    (R.inside h.mem).persistent (Nat.two_pow_pos _) (tail_in_base h.mem h.level)
    (fun _ hx => (mem_filter.mp hx).2)
    (((by decide : 0 < 2).trans_le hk.large).trans_le hr.many) (hr.inv hk) hm
  apply Selection.pad_from_free h.mem h.terminal ha h.pad_pos
  rw [MaskInduction.Factor.z,ha,supp_persistent]
  linarith only [he]

theorem Stop.pad_narrow (h : Stop R p c κ t k i j₀)
    (ha : (p i).H = persistent H (R.cell i).H)
    (hr : Rule H t c.K (R.band i)) (hl : Light H t d κ (R.band i))
    (hk : Calibrated θ c κ) (hc : Critical c (p i))
    (hg : (p i).d*(p i).z^6 < 2^R.band i) :
    (2:ℝ)^(R.band i) ≤ 2*R.pad i*((1+((p i).z:ℝ))^4 *
      (2:ℝ)^(192*κ * deficit (p i).H)) := by
  obtain ⟨D,hd,hD⟩ := Factor.narrow_run hc hg
  rw [ha,supp_persistent] at hD
  have hm : (WeightedPoset.mass H.weight
        (Free (R.cell i).H (B.base (R.parent i)).H):ℝ) ≤
      κ * ((2^(R.band i):ℕ):ℝ) * (tail H t (R.band i)).card := by
    push_cast
    exact free_mass h.mem h.level hl
  have he := free_narrow H.weight H.positive (B.base _).H_convex
    (R.inside h.mem).persistent (Nat.two_pow_pos _) (tail_in_base h.mem h.level)
    (fun _ hx => (mem_filter.mp hx).2) (hk.large.trans hr.many) (hr.inv hk) hm hd
  apply Selection.pad_from_free h.mem h.terminal ha h.pad_pos
  rw [ha]
  linarith only [he,mul_le_mul_of_nonneg_left hD hk.positive.le]


/-- The terminal estimate, with the restriction used only when the
critical equal-weight class is already contained in the initial cell. -/
theorem Stop.paid {N : ℕ} (h : Stop R p c κ t k i j₀)
    (ha : (p i).H = persistent H (R.cell i).H)
    (hk : Calibrated θ c κ) (hl : c.threshold ≤ (p i).l)
    (hn : N ≤ (p i).H.size)
    (hr : Rule H t c.K (R.band i) → Critical c (p i) → 2^R.band i ≤ d*(p i).d →
      (N:ℝ) ≤ (p i).z * (2:ℝ)^(24 * deficit (p i).H)) :
    Paid θ c 22 (p i) N (R.pad i) (R.above i) := by
  rcases h.cases with ⟨_,he,_,hs⟩ | ⟨hu,hv,hw⟩
  · apply (p i).paid_short hn ((h.step ha hl).trans hs)
    have hi : R.above i = 0 := by
      unfold Selection.above
      rwa [higher_const h.mem (R.cell i).lo_at h.level]
    rw [hi,Nat.cast_zero]
    exact add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (zero_le_one.trans (deficit_ge_one _)))
  have hp := h.pad_weight ha hu hv hk
  by_cases hc : Critical c (p i)
  · obtain ⟨hd,hs⟩ := hw hc
    have hj : (R.above i:ℝ) ≤ (c.critical:ℝ) + 1000 * deficit (p i).H :=
      (Selection.above_le h.mem ha hd).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rcases hs with hs|hs
    · apply (p i).paid_noncentral hk.small hj hc.2 (hr hu hc hs)
      rw [pow_succ,mul_comm] at hd
      apply stepLoss_le (g := 2^R.band i) h.pad_pos hk.positive.le
        (Nat.cast_nonneg _) hd.le
      push_cast
      exact hp
    apply (p i).paid_small_span hn hk.small hj h.pad_pos hs
    push_cast
    exact h.pad_narrow ha hu hv hk hc hs
  apply (p i).paid_noncritical hn (by norm_num) hk.small (Selection.above_lt h.mem ha).le
  · rcases le_or_gt (p i).z c.critical with hs|hs
    · exact (Nat.cast_le.mpr hs).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (zero_le_one.trans (deficit_ge_one _))))
    exact (le_of_not_gt (fun hh => hc ⟨hs,hh⟩)).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  apply stepLoss_band (j₀ := 2^j₀) (g := 2^R.band i) h.pad_pos
    (Nat.two_pow_pos _) hk.positive.le (Nat.cast_nonneg _)
  · exact_mod_cast h.step ha hl
  · push_cast
    exact hp
  · push_cast
    exact h.loss
  · exact Nat.two_pow_pos _

end Band
#print axioms Factor.narrow_run
#print axioms Selection.above_le
#print axioms Selection.pad_from_free
#print axioms Band.Stop.pad_weight
#print axioms Band.Stop.pad_narrow
#print axioms Band.Stop.paid
end MaskInduction
