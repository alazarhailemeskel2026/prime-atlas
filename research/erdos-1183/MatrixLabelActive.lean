import MatrixLabelWindow
import MatrixFreqCatalog

/-!
# Prices of arbitrary subintervals and matrix classes

The estimate for an interval [v,u] is independent of the lower endpoint
and the first retained index. At a single index the price of a prescribed
pair is the price of its x vector plus two row prices when unmarked. A
common upper bound of three x prices covers all marking choices.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset Real
open scoped Classical
noncomputable section

variable {J : Finset ℕ} {first s : ℕ} {c C u v : ℝ} {p : ℕ → ℝ}

theorem cube_bound {j : ℕ} (_hu : 0 ≤ u) (hj : (j:ℝ)^4 ≤ u) :
    (j:ℝ)^3 ≤ u^(3/4:ℝ) := by
  have h := rpow_le_rpow (by positivity) hj (show 0 ≤ (3/4:ℝ) by norm_num)
  rwa [← rpow_natCast_mul (by positivity),show ((4:ℕ):ℝ)*(3/4) = (↑(3:ℕ):ℝ) by norm_num,
    rpow_natCast] at h

private theorem cubic_before (c : ℝ) (j : ℕ) :
    (∑ i ∈ range j, 4*c*(i:ℝ)^3) = c*(j:ℝ)^2*((j:ℝ)-1)^2 := by
  cases j with
  | zero => simp
  | succ n =>
    rw [cubic_sum]
    push_cast
    ring

theorem Profile.slice (h : Profile first c C p) (hu : 1 ≤ u) (hv : v ≤ u)
    (hJ : ∀ j ∈ J, first ≤ j ∧ v ≤ (j:ℝ)^4 ∧ (j:ℝ)^4 ≤ u) :
    ∑ j ∈ J, p j ≤ c*(u-v) + (5*c+2*C)*u^(3/4:ℝ) := by
  have hc := h.rate
  have hC := h.error
  have hu₀ := zero_le_one.trans hu
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    have h₁ := sub_nonneg.mpr hv
    positivity

  let i := J.min' hne
  have hi := hJ i (J.min'_mem hne)
  have hd : Disjoint (range i) J := by
    rw [disjoint_left]
    intro j hj hk
    exact (mem_range.mp hj).not_ge (J.min'_le j hk)
  let q (j : ℕ) : ℝ := 4*c*(j:ℝ)^3+C
  have hq : Profile 0 c C q := by
    refine ⟨hc,hC,fun _ _ => by unfold q; positivity,fun _ _ => le_rfl,?_⟩
    intro j _
    unfold q
    linarith
  have he : ∀ j ∈ range i ∪ J, 0 ≤ j ∧ (j:ℝ)^4 ≤ u := by
    intro j hj
    refine ⟨Nat.zero_le _,?_⟩
    rcases mem_union.mp hj with hj | hj
    · have hji : (j:ℝ) ≤ i := Nat.cast_le.mpr (mem_range.mp hj).le
      exact (pow_le_pow_left₀ (by positivity) hji 4).trans hi.2.2
    exact (hJ j hj).2.2
  have hb := hq.sum_le hu he
  rw [sum_union hd] at hb
  have hl : c*v-2*c*u^(3/4:ℝ) ≤ ∑ j ∈ range i, q j := by
    have h₁ (j : ℕ) (_ : j ∈ range i) : 4*c*(j:ℝ)^3 ≤ q j :=
      le_add_of_nonneg_right hC
    apply le_trans _ (sum_le_sum h₁)
    rw [cubic_before]
    have hx := cube_bound hu₀ hi.2.2
    linarith [mul_le_mul_of_nonneg_left hi.2.1 hc,mul_le_mul_of_nonneg_left hx hc,
      mul_nonneg hc (sq_nonneg (i:ℝ))]
  apply (sum_le_sum (fun j hj => h.upper j (hJ j hj).1)).trans
  change ∑ j ∈ J, q j ≤ _
  linarith

namespace Schedule
variable (G : Schedule s c) {m : ℕ}

theorem qProfile (hs : 0 < s) (hc : 0 ≤ c) : Profile G.first c s G.qBits :=
  G.interval.profile hs hc

theorem fProfile (hs : 0 < s) (hc : 0 ≤ c) : Profile G.first (c/100) (2*s) G.fBits :=
  (G.qProfile hs hc).hundredth fun j _ =>
    ⟨(G.scale j).fpos,(G.regular j).F_low,(G.regular j).F_high⟩

theorem qnonneg (j : ℕ) : 0 ≤ G.qBits j :=
  mul_nonneg (Nat.cast_nonneg s) (logb_nonneg (by norm_num)
    (by exact_mod_cast (G.scale j).qpos))

theorem fnonneg (j : ℕ) : 0 ≤ G.fBits j :=
  mul_nonneg (Nat.cast_nonneg s) (logb_nonneg (by norm_num)
    (by exact_mod_cast (G.scale j).fpos))

theorem f_le_q (j : ℕ) : G.fBits j ≤ G.qBits j := by
  have h : (G.scale j).F ≤ (G.scale j).Q :=
    (Nat.le_mul_of_pos_left _ (G.scale j).ppos).trans (G.scale j).product
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
  exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast (G.scale j).fpos)
    (by exact_mod_cast h)

theorem bits_bounds (marked : ℕ → Prop) (j : ℕ) :
    G.qBits j ≤ G.bitsAt marked j ∧ G.bitsAt marked j ≤ 3*G.qBits j := by
  unfold bitsAt
  split <;> constructor <;> linarith [G.qnonneg j,G.fnonneg j,G.f_le_q j]

theorem xBits_lower (hs : 0 < s) (hc : 0 ≤ c) (hm : 1 ≤ m)
    {cutoff : ℕ} (hcut : m ≤ cutoff) :
    c*m-(4*c+2*(4*c*(G.first:ℝ)^3+s))*(m:ℝ)^(3/4:ℝ) ≤ G.xBits cutoff := by
  have hsub : G.prefixRoots m ⊆ G.prefixRoots cutoff := fun _ hj =>
    G.prefixRoots_iff.mpr ⟨(G.prefixRoots_iff.mp hj).1,(G.prefixRoots_iff.mp hj).2.trans hcut⟩
  have he (j : ℕ) : j ∈ G.prefixRoots m ↔ G.first ≤ j ∧ (j:ℝ)^4 ≤ m := by
    rw [G.prefixRoots_iff]
    norm_cast
  exact ((G.qProfile hs hc).sum_ge (by exact_mod_cast hm) he).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => G.qnonneg j))

theorem xBits_le (cutoff : ℕ) (marked : ℕ → Prop) :
    G.xBits cutoff ≤ G.bits cutoff marked :=
  sum_le_sum fun j _ => (G.bits_bounds marked j).1

theorem bits_all (cutoff : ℕ) :
    G.bits cutoff (fun _ => True) = G.xBits cutoff := by
  simp only [bits,bitsAt,xBits,if_true,add_zero]

theorem prefix_count (m : ℕ) :
    (G.prefixRoots m).card ≤ fourthCap m := by
  rw [prefixRoots,Nat.card_Icc]
  have := G.positive
  omega

end Schedule

#print axioms Profile.slice
#print axioms Schedule.fProfile
#print axioms Schedule.xBits_lower

end
end MatrixLabel

/-!
# The retained set for simultaneous frequency tests

The upper cut is m minus a fixed dimension-dependent multiple of m^(3/4).
The lower cut discards resolutions Q ≤ m^100. Every suffix has controlled
size and total Q price. These bounds use only deterministic scale data and
are uniform over all choices of test descriptions.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset Real MatrixFreq
noncomputable section

variable {s m l : ℕ} {c : ℝ}

def margin (s : ℕ) : ℝ := 1000*((s:ℝ)+10)^2
def slack (m : ℕ) : ℝ := (m:ℝ)^(3/4:ℝ)

theorem margin_one (s : ℕ) : 1 ≤ margin s := by
  unfold margin
  nlinarith [Nat.cast_nonneg (α := ℝ) s]

theorem slack_nonneg (m : ℕ) : 0 ≤ slack m := by unfold slack; positivity

theorem cap_slack (m : ℕ) : (fourthCap m:ℝ)^3 ≤ slack m :=
  cube_bound (Nat.cast_nonneg _) ((le_fourthCap (Nat.cast_nonneg _)).mp le_rfl)

theorem cap_power (m : ℕ) : fourthCap m ^ 4 ≤ m := by
  exact_mod_cast (show (fourthCap m:ℝ)^4 ≤ m from
    (le_fourthCap (Nat.cast_nonneg _)).mp le_rfl)

structure Smooth (s : ℕ) (c : ℝ) (m : ℕ) : Prop where
  side : 1 ≤ s
  lo : 0 ≤ c
  hi : c ≤ 1/1000
  rich : 128+s+s*s ≤ fourthCap m
  room : 2*margin s ≤ fourthCap m
  exp : m ≤ 2^fourthCap m

namespace Smooth
variable (h : Smooth s c m)
include h

theorem cap_big : 128 ≤ fourthCap m := by have := h.rich; omega

theorem large : 128 ≤ m :=
  h.cap_big.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (cap_power m))

theorem cap_one : 1 ≤ (fourthCap m:ℝ) := by
  exact_mod_cast (show 1 ≤ fourthCap m by have := h.cap_big; omega)

theorem cap_linear : 16*fourthCap m ≤ m := by
  have ht := h.cap_big
  have h₁ : 16 ≤ fourthCap m^3 := (by decide : 16 ≤ 128^3).trans
    (Nat.pow_le_pow_left ht 3)
  exact ((Nat.mul_le_mul_right (fourthCap m) h₁).trans_eq
    (pow_succ (fourthCap m) 3).symm).trans (cap_power m)

theorem cap_le : (fourthCap m : ℝ) ≤ slack m :=
  (le_self_pow₀ h.cap_one (by decide : 3 ≠ 0)).trans (cap_slack m)

theorem cap_square : (fourthCap m : ℝ)^2 ≤ slack m :=
  (pow_le_pow_right₀ h.cap_one (by decide : 2 ≤ 3)).trans (cap_slack m)

theorem slack_big : 1 ≤ slack m := h.cap_one.trans h.cap_le

theorem slack_le : slack m ≤ m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := h.large; omega)
  exact (rpow_le_rpow_of_exponent_le hm (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)

theorem cut_le : margin s * slack m ≤ (m:ℝ)/2 := by
  have h₁ := h.room.trans (Nat.floor_le
    (show 0 ≤ (m:ℝ)^(1/4:ℝ) by positivity))
  have hm : 0 < m := by have := h.large; omega
  have h₂ : (m:ℝ)^(1/4:ℝ)*slack m = m := by
    rw [slack,← rpow_add (by positivity),show (1/4:ℝ)+3/4 = 1 by norm_num,
      rpow_one]
  linarith [mul_le_mul_of_nonneg_right h₁ (slack_nonneg m)]

theorem log_le : logb 2 (m:ℝ) ≤ fourthCap m := by
  have hm : 0 < m := by have := h.large; omega
  have hs : (m : ℝ) ≤ 2^fourthCap m := by exact_mod_cast h.exp
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hs
  rwa [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hl

end Smooth

namespace Schedule
variable (G : Schedule s c)

/-- Retained roots and their associated exponent set. -/
def activeRoots (m : ℕ) :=
  (G.prefixRoots m).filter fun j =>
    ((j^4:ℕ):ℝ) + margin s * slack m ≤ m ∧ m^100 < (G.scale j).Q

def active (m : ℕ) : Finset ℕ := (G.activeRoots m).image (· ^ 4)

@[simp] theorem level_fourth (j : ℕ) : G.atLevel (j^4) = G.scale j := by
  rw [atLevel,fourthCap_pow]

theorem active_iff {j : ℕ} :
    j ∈ G.activeRoots m ↔ G.first ≤ j ∧ j^4 ≤ m ∧
      ((j^4:ℕ):ℝ) + margin s * slack m ≤ m ∧ m^100 < (G.scale j).Q := by
  rw [activeRoots,mem_filter,G.prefixRoots_iff,and_assoc]

theorem active_below (hl : l ∈ G.active m) : l ≤ m := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  exact (G.active_iff.mp hj).2.1

theorem active_floor (hl : l ∈ G.active m) : m^100 < (G.atLevel l).Q := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  rw [level_fourth]
  exact (G.active_iff.mp hj).2.2.2

theorem active_gap (hl : l ∈ G.active m) : margin s * slack m ≤ ((m-l:ℕ):ℝ) := by
  rw [Nat.cast_sub (G.active_below hl)]
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  linarith [(G.active_iff.mp hj).2.2.1]

theorem active_range (hl : l ∈ G.active m) :
    slack m ≤ ((m-l:ℕ):ℝ) :=
  (le_mul_of_one_le_left (slack_nonneg m) (margin_one s)).trans (G.active_gap hl)

theorem active_count (m : ℕ) : (G.active m).card ≤ fourthCap m :=
  card_image_le.trans ((card_filter_le _ _).trans (G.prefix_count m))

theorem suffix_count (m l : ℕ) : (suffix (G.active m) l).card ≤ fourthCap m :=
  (card_filter_le _ _).trans (G.active_count m)

theorem fourth_inj : Function.Injective (fun j : ℕ => j^4) := by
  intro a b he
  rcases lt_trichotomy a b with h|h|h
  · exact ((Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).ne he).elim
  · exact h
  · exact ((Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).ne he.symm).elim

theorem suffix_sum (p : ℕ → ℝ) : (∑ r ∈ suffix (G.active m) l, p (fourthCap r)) =
    ∑ j ∈ G.activeRoots m with l ≤ j^4, p j := by
  rw [suffix,active,filter_image,sum_image fourth_inj.injOn]
  simp only [fourthCap_pow]

theorem suffix_price (h : Smooth s c m) (hl : l ∈ G.active m) :
    ∑ r ∈ suffix (G.active m) l, G.qBits (fourthCap r) ≤
      c*((m-l:ℕ):ℝ) + (5*c+2*s)*slack m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := h.large; omega)
  have hlm := G.active_below hl
  rw [G.suffix_sum,Nat.cast_sub hlm]
  apply (G.qProfile h.side h.lo).slice hm (Nat.cast_le.mpr hlm)
  intro j hj
  obtain ⟨hj,h₁⟩ := mem_filter.mp hj
  obtain ⟨h₂,h₃,_⟩ := G.active_iff.mp hj
  exact ⟨h₂,by exact_mod_cast h₁,by exact_mod_cast h₃⟩

theorem suffix_hundredth (h : Smooth s c m) (hl : l ∈ G.active m) :
    ∑ r ∈ suffix (G.active m) l, G.qBits (fourthCap r) ≤ ((m-l:ℕ):ℝ)/100 := by
  apply (G.suffix_price h hl).trans
  have hgap := G.active_gap hl
  have hb : 1000*(5*c+2*s) ≤ margin s := by
    unfold margin
    nlinarith [h.hi,Nat.cast_nonneg (α:=ℝ) s]
  linarith [mul_le_mul_of_nonneg_right hb (slack_nonneg m),
    mul_le_mul_of_nonneg_right h.hi (Nat.cast_nonneg (α:=ℝ) (m-l))]

theorem q_bound (h : Smooth s c m) (hl : l ∈ G.active m) :
    ((G.atLevel l).Q : ℝ) ≤ (2:ℝ)^(((m-l:ℕ):ℝ)/40) := by
  have hm : l ∈ suffix (G.active m) l := mem_filter.mpr ⟨hl,le_rfl⟩
  have h₁ : G.qBits (fourthCap l) ≤ ((m-l:ℕ):ℝ)/100 :=
    (single_le_sum (f:=fun r : ℕ => G.qBits (fourthCap r))
      (fun r _ => G.qnonneg (fourthCap r)) hm).trans (G.suffix_hundredth h hl)
  have hp : 0 < ((G.atLevel l).Q:ℝ) := by exact_mod_cast (G.atLevel l).qpos
  have hx := logb_nonneg (by norm_num : (1:ℝ) < 2) (show 1 ≤ ((G.atLevel l).Q:ℝ) by
    exact_mod_cast (G.atLevel l).qpos)
  have h₂ := le_mul_of_one_le_left hx (show 1 ≤ (s:ℝ) by exact_mod_cast h.side)
  have h₃ := h₂.trans h₁
  apply (logb_le_logb (by norm_num : (1:ℝ) < 2) hp (by positivity)).mp
  rw [logb_rpow (by norm_num) (by norm_num)]
  linarith [Nat.cast_nonneg (α:=ℝ) (m-l)]

end Schedule

#print axioms Smooth.cut_le
#print axioms Schedule.suffix_price
#print axioms Schedule.suffix_hundredth
#print axioms Schedule.q_bound

end
end MatrixLabel
