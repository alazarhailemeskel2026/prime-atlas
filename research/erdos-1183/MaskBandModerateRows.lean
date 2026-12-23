import MaskBandLight

/-!
# Eligible bands at a moderate scale

For a positive integer scale d, cap the weights at the largest power
of two below or equal to d. This changes only the label of the top
band and keeps the original carrier and active sets. All mass bounds
below use the original weights.

A level of active weight greater than d/8 has an eligible row. A
largest such row controls every common-weight class of weight D with
d = v D and v no larger than the class size plus one. It also bounds
the weight below the relative cutoff by κ g m / 100.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel MaskInduction
open scoped Classical
noncomputable section

namespace SumsetModerate.Bands

def trim (P : Candidate) (d : ℕ) : Candidate where
  carrier := P.carrier
  weight := fun x => min (P.weight x) (2^(Nat.log 2 d))
  positive := fun x => lt_min (P.positive x) (by positivity)
  shift := P.shift

def rowCount (P : Candidate) (d t j : ℕ) := (Band.row (trim P d) t j).card

def Eligible (P : Candidate) (d t j : ℕ) :=
  d ≤ 10^6 * 2^j * (rowCount P d t j)^2

structure Best (P : Candidate) (d t j : ℕ) : Prop where
  eligible : Eligible P d t j
  greatest : ∀ y, Eligible P d t y → rowCount P d t y ≤ rowCount P d t j

variable {P : Candidate} {d t j r y D v m : ℕ} {κ : ℝ}

theorem trim_le (P : Candidate) (d : ℕ) (x : P.carrier) :
    (trim P d).weight x ≤ P.weight x := min_le_left _ _

theorem trim_scale (P : Candidate) (hd : 0 < d) (x : P.carrier) :
    (trim P d).weight x ≤ d :=
  (min_le_right _ _).trans (Nat.pow_log_le_self _ hd.ne')

theorem eligible_iff :
    d ≤ 10^6 * 2^j * m^2 ↔ Real.sqrt d ≤ 1000 * (m:ℝ) * Band.root j := by
  have hp : 0 ≤ 1000 * (m:ℝ) * Band.root j :=
    mul_nonneg (by positivity) (Band.root_pos _).le
  have hh : (1000 * (m:ℝ) * Band.root j)^2 = ((10^6 * 2^j * m^2:ℕ):ℝ) := by
    rw [mul_pow,Band.root_sq]
    push_cast
    ring
  rw [← Real.sqrt_sq hp,Real.sqrt_le_sqrt_iff (sq_nonneg _),hh,Nat.cast_le]

theorem Eligible.many (h : Eligible P d t j) (hd : 0 < d) : 0 < rowCount P d t j := by
  by_contra! hn
  have he : rowCount P d t j = 0 := Nat.eq_zero_of_le_zero hn
  simp [Eligible,he] at h
  omega

theorem Eligible.occupied (h : Eligible P d t j) (hd : 0 < d) :
    Occupied (trim P d) j (U P.carrier t) := Band.row_pos.mp (h.many hd)

theorem Eligible.scale (h : Eligible P d t j) (hd : 0 < d) : 2^j ≤ d := by
  obtain ⟨x,_,hx,_⟩ := h.occupied hd
  exact hx.trans (trim_scale P hd x)

theorem Eligible.index (h : Eligible P d t j) (hd : 0 < d) : j ≤ Nat.log 2 d :=
  Nat.le_log_of_pow_le (by decide) (h.scale hd)

theorem ineligible (h : ¬ Eligible P d t j) :
    (rowCount P d t j:ℝ) * Band.root j ≤ Real.sqrt d / 1000 := by
  have hh : ¬ Real.sqrt d ≤ 1000 * (rowCount P d t j:ℝ) * Band.root j :=
    fun h' => h (eligible_iff.mpr h')
  linarith only [not_le.mp hh]

theorem row_below (hj : j ≤ Nat.log 2 d) :
    (Band.row P t j).card ≤ rowCount P d t j := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,hlo,hhi⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,le_min hlo (Nat.pow_le_pow_right (by decide) hj),
    (trim_le P d x).trans_lt hhi⟩

/-- Sum the masses of the rows below the cutoff. -/
theorem low_mass {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ y ∈ Band.lightRows P t r j, ((Band.row P t y).card:ℝ) * Band.root y ≤ u) :
    Real.sqrt r * (WeightedPoset.mass P.weight (Band.lightAtoms P t r j):ℝ) ≤
      8 * u * Band.root j := by
  let Y := Band.lightRows P t r j
  have hs : (WeightedPoset.mass P.weight (Band.lightAtoms P t r j):ℝ) ≤
      2 * u * ∑ y ∈ Y, Band.root y := by
    have hm := (Nat.cast_le (α := ℝ)).mpr (Band.light_mass_le P t r j)
    rw [Nat.cast_sum] at hm
    refine hm.trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    have hl := mul_le_mul_of_nonneg_right (h _ hy) (Band.root_pos y).le
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,← Band.root_sq]
    linarith only [hl]
  have hg := Band.root_sum_cut (d := r) (j := j) Y (fun _ hy => Band.light_rows_cut hy)
  refine (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*u by positivity)]

theorem eligible_exists (hd : 0 < d)
    (hm : d < 8 * WeightedPoset.mass P.weight (U P.carrier t)) :
    ∃ j, Eligible P d t j := by
  by_contra! hn
  let a := Nat.log 2 d
  have htop : 2^a ≤ d := Nat.pow_log_le_self _ hd.ne'
  have hbelow : Band.lightAtoms P t 1 a = U P.carrier t := by
    apply filter_true_of_mem
    intro x hx
    rw [one_mul]
    by_contra! h
    have he : (trim P d).weight x = 2^a := min_eq_right h
    have ho : Occupied (trim P d) a (U P.carrier t) := by
      refine ⟨x,hx,he.ge,?_⟩
      rw [he]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hc : 0 < rowCount P d t a := Band.row_pos.mpr ho
    apply hn a
    have hs : d < 2 * 2^a := by
      have h' : d < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
      rwa [pow_succ,mul_comm] at h'
    exact hs.le.trans ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 10^6)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hc _)))
  have hu (y : ℕ) (hy : y ∈ Band.lightRows P t 1 a) :
      ((Band.row P t y).card:ℝ) * Band.root y ≤ Real.sqrt d / 1000 := by
    have hle : y ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (by simpa only [one_mul] using (Band.light_rows_cut hy).le)
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (row_below (P := P) (t := t) (d := d) hle))
      (Band.root_pos _).le).trans (ineligible (hn y))
  have hsum := low_mass (by positivity) hu
  rw [hbelow,Nat.cast_one,Real.sqrt_one,one_mul] at hsum
  have hroot : Band.root a ≤ Real.sqrt d :=
    Real.sqrt_le_sqrt (by exact_mod_cast htop)
  have hmul := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg d)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg d)] at hmul
  have hm' : (d:ℝ) < 8 * (WeightedPoset.mass P.weight (U P.carrier t):ℝ) :=
    by exact_mod_cast hm
  linarith only [hsum,hmul,hm',Nat.cast_nonneg (α := ℝ) d]

theorem best_exists (hd : 0 < d)
    (hm : d < 8 * WeightedPoset.mass P.weight (U P.carrier t)) :
    ∃ j, Best P d t j := by
  obtain ⟨a,ha⟩ := eligible_exists hd hm
  let Y := (range (Nat.log 2 d + 1)).filter (Eligible P d t)
  have hy (y : ℕ) (h : Eligible P d t y) : y ∈ Y :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.index hd)),h⟩
  obtain ⟨j,hj,hmax⟩ := Y.exists_max_image (rowCount P d t) ⟨_,hy a ha⟩
  exact ⟨j,(mem_filter.mp hj).2,fun y he => hmax y (hy y he)⟩

theorem Best.light (h : Best P d t j) (hd : 0 < d) (hr : 0 < r)
    (hcut : 800 ≤ κ * Real.sqrt r) :
    (WeightedPoset.mass P.weight (Band.lightAtoms P t r j):ℝ) ≤
      κ * (2:ℝ)^j * rowCount P d t j / 100 := by
  let m := rowCount P d t j
  have hu (y : ℕ) (hy : y ∈ Band.lightRows P t r j) :
      ((Band.row P t y).card:ℝ) * Band.root y ≤ (m:ℝ) * Band.root j := by
    have hle : y ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ hr).trans (Band.light_rows_cut hy).le)
    have he := row_below (P := P) (t := t) (hle.trans (h.eligible.index hd))
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Band.root_pos _).le).trans ?_
    by_cases hey : Eligible P d t y
    · exact mul_le_mul (Nat.cast_le.mpr (h.greatest _ hey)) (Band.root_mono hle)
        (Band.root_pos _).le (Nat.cast_nonneg _)
    refine (ineligible hey).trans ?_
    have hh := eligible_iff.mp h.eligible
    unfold m
    linarith only [hh]
  have hs := low_mass (mul_nonneg (Nat.cast_nonneg m) (Band.root_pos j).le) hu
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
  refine hs.trans ?_
  rw [← Band.root_sq]
  have hmul := mul_le_mul_of_nonneg_right hcut
    (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg (Band.root j)))
  unfold m at *
  linarith only [hmul]

/-- The dominant weight class at small excess automatically makes
its own band eligible. It cannot outnumber the chosen row. -/
theorem Best.maximal (h : Best P d t j) (hd : 0 < d) {X : Finset P.carrier}
    (hx : X ⊆ U P.carrier t) (hD : 0 < D) (he : d = v*D)
    (hv : v ≤ X.card+1) (hw : ∀ u ∈ X, P.weight u = D) :
    X.card ≤ rowCount P d t j := by
  by_cases hzero : X.card = 0
  · exact hzero.le.trans (Nat.zero_le _)
  have hv' : 0 < v := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,zero_mul] at he
    omega
  have hD' : D ≤ d := by rw [he]; exact Nat.le_mul_of_pos_left _ hv'
  let y := Nat.log 2 D
  have hlow : 2^y ≤ D := Nat.pow_log_le_self _ hD.ne'
  have hhigh : D < 2^(y+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hrow : X.card ≤ rowCount P d t y := by
    refine le_trans (card_le_card ?_) (row_below (P := P) (t := t)
      (Nat.le_log_of_pow_le (by decide : 1 < 2) (hlow.trans hD')))
    intro x hx'
    exact mem_filter.mpr ⟨hx hx',by rw [hw x hx']; exact ⟨hlow,hhigh⟩⟩
  have hh : v*2 ≤ 10^6 * (rowCount P d t y)^2 := by
    have hs : rowCount P d t y ≤ (rowCount P d t y)^2 := Nat.le_self_pow (by decide) _
    omega
  refine hrow.trans (h.greatest y ?_)
  have hle : D ≤ 2*2^y := by
    rw [pow_succ,mul_comm] at hhigh
    exact hhigh.le
  calc
    d = v*D := he
    _ ≤ v*(2*2^y) := Nat.mul_le_mul_left _ hle
    _ = v*2*2^y := (mul_assoc _ _ _).symm
    _ ≤ 10^6 * (rowCount P d t y)^2 * 2^y := Nat.mul_le_mul_right _ hh
    _ = _ := mul_right_comm _ _ _

#print axioms best_exists
#print axioms Best.light
#print axioms Best.maximal
end SumsetModerate.Bands
