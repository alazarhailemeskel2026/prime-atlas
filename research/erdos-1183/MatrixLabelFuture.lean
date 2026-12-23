import MatrixLabelSample

/-!
# A single future boundary

Changing the rounded argument by one tick changes each unreduced bin by
at most one. The matrix entry can also wrap at either end. The exact phase
splits into the old phase, a known shift and a small remainder. These
bounds hold in both directions and are independent of all resolutions.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {α β ι σ : Type*} {P : α → Prop} {m n : ℕ}

/-- Split a cover according to a finite list of witnesses. The witness
does not have to be a unique or canonical choice. -/
theorem Cost.alternatives {v : α → β} (A : Finset ι) (Q : ι → α → Prop)
    (hw : ∀ a, P a → ∃ i ∈ A, Q i a)
    (hc : ∀ i, Cost (fun a => P a ∧ Q i a) v n) : Cost P v (A.card * n) := by
  classical
  choose B hB hb using hc
  refine ⟨A.biUnion B, ?_, ?_⟩
  · have h := card_biUnion_le (s := A) (t := B)
    refine h.trans ((sum_le_sum (g := fun _ => n) fun i _ => hB i).trans ?_)
    rw [sum_const,smul_eq_mul]
  · intro a ha
    obtain ⟨i,hi,hia⟩ := hw a ha
    exact mem_biUnion.mpr ⟨i,hi,hb i a ⟨ha,hia⟩⟩

/-- Any unreduced integer floor changes by at most one on this scale. -/
theorem tick_step {u : ℝ} {δ : ℤ} (hu : |u| ≤ 1) (hd : |δ| ≤ 1) (t : ℤ) :
    |⌊u * (t + δ : ℤ)⌋ - ⌊u * t⌋| ≤ 1 := by
  have h : |u * δ| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hu (abs_nonneg _) (by exact_mod_cast hd)
  have hl : ⌊u*t⌋ - 1 ≤ ⌊u * (t + δ : ℤ)⌋ := by
    rw [← Int.floor_sub_one,Int.cast_add,mul_add]
    exact Int.floor_mono (by linarith [(abs_le.mp h).1])
  have hh : ⌊u * (t + δ : ℤ)⌋ ≤ ⌊u*t⌋ + 1 := by
    rw [← Int.floor_add_one,Int.cast_add,mul_add]
    exact Int.floor_mono (by linarith [(abs_le.mp h).2])
  exact abs_le.mpr (by omega)

/-- Scalar changes after wrap. -/
theorem wrap_step (R : ℕ) (hR : 0 < R) {a b : ℤ} (h : |b-a| ≤ 1) :
    ∃ w : ℤ, |w| ≤ 1 ∧ b % (R : ℤ) - a % (R : ℤ) = b - a - R*w := by
  let q := (R : ℤ)
  have hq : 0 < q := by unfold q; exact_mod_cast hR
  let t := a % q + (b-a)
  have ht : t % q = b % q := by
    have he := ((Int.mod_modEq a q).add_right (b-a)).eq
    rw [show a + (b-a) = b by omega] at he
    exact he
  have hl : -1 ≤ t / q := by
    rw [Int.le_ediv_iff_mul_le hq,neg_one_mul]
    have := Int.emod_nonneg a hq.ne'
    obtain ⟨_,_⟩ := abs_le.mp h
    omega
  have hu : t / q < 2 := by
    rw [Int.ediv_lt_iff_lt_mul hq]
    have := Int.emod_lt_of_pos a hq
    obtain ⟨_,_⟩ := abs_le.mp h
    omega
  refine ⟨t/q, abs_le.mpr (by omega), ?_⟩
  have he := Int.emod_add_mul_ediv t q
  rw [ht] at he
  change b % q - a % q = b - a - q * (t/q)
  omega

def tipPrice (s : ℕ) : ℕ := (3^s * (9^s)^s) * (2*(s+2)+1)^s

namespace Sample
variable (M : Sample σ) (S : Scale) (δ : ℤ)

/-- A letter read δ rounded grid ticks from the anchor. -/
def tipX (l : σ) : ℤ := ⌊M.xi l * (M.grid.ticks 0 + δ : ℤ)⌋ % (S.Q : ℤ)

def tipY (a l : σ) : ℤ := ⌊M.zeta a l * (M.grid.ticks 0 + δ : ℤ)⌋ % (S.P : ℤ)

def changeX (l : σ) : ℤ :=
  ⌊M.xi l * (M.grid.ticks 0 + δ : ℤ)⌋ - ⌊M.xi l * M.grid.ticks 0⌋

def changeY (a l : σ) : ℤ := M.tipY S δ a l - M.Y S 0 a l

theorem tip_x_eq (l : σ) : M.tipX S δ l = (M.x S 0 l + M.changeX δ l) % (S.Q : ℤ) := by
  have he := ((Int.mod_modEq ⌊M.xi l * M.grid.ticks 0⌋ (S.Q : ℤ)).add_right
    (M.changeX δ l)).eq
  unfold changeX at he
  rw [add_comm ⌊M.xi l * M.grid.ticks 0⌋ (_ - _),sub_add_cancel] at he
  exact he.symm

theorem tip_y_range (a l : σ) : 0 ≤ M.tipY S δ a l ∧ M.tipY S δ a l < S.P := by
  have hp : 0 < (S.P : ℤ) := by exact_mod_cast S.ppos
  exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩

variable {U : Sample σ → Prop}

theorem change_y_cost (hd : |δ| ≤ 1) (hv : ∀ M, U M → M.Valid) (a l : σ) :
    Cost U (fun N => N.changeY S δ a l) 9 := by
  let A : Finset ℤ := Icc (-1) 1
  let d (N : Sample σ) := ⌊N.zeta a l * (N.grid.ticks 0 + δ : ℤ)⌋ -
    ⌊N.zeta a l * N.grid.ticks 0⌋
  let f (p : ℤ × ℤ) := p.1 - S.P * p.2
  refine ⟨(A ×ˢ A).image f, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_product,show A.card = 3 by rw [show A = Icc (-1) 1 by rfl,Int.card_Icc];rfl]
  · intro N hn
    have h : |d N| ≤ 1 := tick_step ((hv N hn).zeta_bound a l) hd _
    obtain ⟨w,hw,he⟩ := wrap_step S.P S.ppos h
    exact mem_image.mpr ⟨(d N,w),mem_product.mpr
      ⟨mem_Icc.mpr (abs_le.mp h),mem_Icc.mpr (abs_le.mp hw)⟩,he.symm⟩

variable [Fintype σ]

def tip (δ : ℤ) : Letter σ :=
  (M.tipX S δ,fun a => bin S.F S.Q (dot (M.tipY S δ a) (M.tipX S δ)),
    (M.grid.ticks 0 + δ) % 2)

theorem tip_eq {j : ℤ} (h : M.grid.ticks j - M.grid.ticks 0 = δ) :
    M.letter S j = M.tip S δ := by
  have ht : M.grid.ticks j = M.grid.ticks 0 + δ := by omega
  unfold letter tip z x Y Grid.cell Grid.parity tipX tipY
  rw [ht]

theorem tip_phase (a : σ) :
    dot (M.tipY S δ a) (M.tipX S δ) ≡
      dot (M.Y S 0 a) (M.x S 0) + dot (M.changeY S δ a) (M.x S 0) +
        dot (M.tipY S δ a) (M.changeX δ) [ZMOD (S.Q : ℤ)] := by
  unfold dot
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_mod
  intro l
  rw [M.tip_x_eq S δ l,changeY]
  apply Int.ModEq.trans ((Int.mod_modEq _ _).mul_left _)
  unfold Int.ModEq
  congr 1
  ring

theorem tip_small (hd : |δ| ≤ 1) (hv : M.Valid) (a : σ) :
    |units S.F S.Q (dot (M.tipY S δ a) (M.changeX δ))| ≤ (Fintype.card σ : ℝ) := by
  have h (l : σ) :
      |units S.F S.Q (M.tipY S δ a l) * M.changeX δ l| ≤ 1 := by
    rw [abs_mul]
    apply mul_le_one₀ (units_small S.qpos S.product (M.tip_y_range S δ a l)) (abs_nonneg _)
    exact_mod_cast (show |M.changeX δ l| ≤ 1 from tick_step (hv.xi_bound l) hd _)
  have he : units S.F S.Q (dot (M.tipY S δ a) (M.changeX δ)) =
      ∑ l, units S.F S.Q (M.tipY S δ a l) * M.changeX δ l := by
    simp only [units,dot,Int.cast_sum,Int.cast_mul,mul_sum,mul_assoc]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => h l).trans (by simp))

end Sample

/-- Knowing the first bin and shift leaves an integral error in a fixed
interval, even when their phases straddle a bin boundary. -/
theorem cost_shifted_bin (S : Scale) (a d : α → ℤ) (k c : ℤ)
    (ha : ∀ x, P x → bin S.F S.Q (a x) = c)
    (hd : ∀ x, P x → |units S.F S.Q (d x)| ≤ (m : ℝ)) :
    Cost P (fun x => bin S.F S.Q (a x + k + d x)) (2*(m+2)+1) := by
  let e (x : α) := ⌊units S.F S.Q (a x + k + d x)⌋ - (⌊units S.F S.Q (a x)⌋ + ⌊units S.F S.Q k⌋)
  have he : Cost P e (2*(m+2)+1) := by
    apply Cost.interval 0
    intro x hx
    rw [sub_zero]
    apply abs_floor_sub_le
    have hid : units S.F S.Q (a x + k + d x) -
        ((⌊units S.F S.Q (a x)⌋ + ⌊units S.F S.Q k⌋ : ℤ) : ℝ) =
        Int.fract (units S.F S.Q (a x)) + Int.fract (units S.F S.Q k) + units S.F S.Q (d x) := by
      simp only [Int.fract,units,Int.cast_add]
      ring
    rw [hid]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) (hd x hx))
    push_cast
    linarith [abs_fract_le (units S.F S.Q (a x)),abs_fract_le (units S.F S.Q k)]
  apply he.determines
  intro x hx y hy h
  have hxy : ⌊units S.F S.Q (a x)⌋ ≡ ⌊units S.F S.Q (a y)⌋ [ZMOD (S.F : ℤ)] :=
    (ha x hx).trans (ha y hy).symm
  have hh := (hxy.add_right ⌊units S.F S.Q k⌋).add_right (e x)
  have hr : ∀ t, ⌊units S.F S.Q (a t)⌋ + ⌊units S.F S.Q k⌋ + e t =
      ⌊units S.F S.Q (a t + k + d t)⌋ := by
    intro t
    unfold e
    omega
  rw [hr x,h,hr y] at hh
  exact hh.eq

#print axioms Sample.tip_phase
#print axioms cost_shifted_bin

end
end MatrixLabel
