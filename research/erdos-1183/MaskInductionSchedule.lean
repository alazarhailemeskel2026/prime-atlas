import MaskInductionPrices
import MaskInductionCut

/-!
# From a band assignment to the transfer estimate

Each used identifier is a central product or a leaf of a charged
partition. A schedule records the assigned ideals, chosen dyadic scale,
longest progression, and the applicable case. This file constructs all
the windows, costs and grouped families from that information.

The remaining assumptions concern earlier estimates, the assignment
rule and the local numerical conditions at its stopping band. The
hypotheses contain no packing estimates, aggregate charges, window
covers or inductive coefficients.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {d i : ℕ} {B : Cells H d} {S : Finset ℕ}
    {θ : Params} {c : Scale} {I : Window} {T D : Finset ℤ}
    {P : Profile} {b : Bool} {w : Signs} {E : Exceptions}

theorem factor_exists (H : Candidate) (h : Nonempty H.carrier) :
    ∃ F : MaskInduction.Factor, F.H = H := by
  let V := (range ((supp H).card+1)).filter fun k => HasRun (supp H) k
  have h₁ : HasRun (supp H) 1 := by
    refine ⟨0,1,Nat.zero_lt_one,?_⟩
    intro j hj
    have : j = 0 := by omega
    simpa [this] using supp_zero H
  have hv (k : ℕ) (hk : HasRun (supp H) k) : k ∈ V := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hk⟩
    obtain ⟨a,d,hr⟩ := hk
    exact Nat.lt_succ_of_le hr.card
  obtain ⟨k,hk,hm⟩ := V.exists_max_image id ⟨1,hv 1 h₁⟩
  obtain ⟨a,e,hr⟩ := (mem_filter.mp hk).2
  exact ⟨⟨H,h,k,a,e,hm _ (hv 1 h₁),hr,fun n hn => hm _ (hv n hn)⟩,rfl⟩

namespace Selection
variable (R : Selection B S)

def bottom (i : ℕ) :=
  if (R.choice i).isSome then A H.carrier (R.cell i).lo else (R.cell i).base

def top (i : ℕ) :=
  if (R.choice i).isSome then WeightedLevel.B H.carrier (R.cell i).hi else (R.cell i).ceiling

def mobile (i : ℕ) := if (R.choice i).isSome then (R.cell i).Q else (R.cell i).Q₀

def above (i : ℕ) := (higher H (R.band i) (R.cell i).lo).card

theorem mobile_le (i : ℕ) : R.mobile i ⊆ (R.cell i).Q := by
  unfold mobile
  split
  · exact Subset.rfl
  · exact Cell.Q₀_subset _

theorem factor (hi : i ∈ S) :
    LevelProduct.Factor (R.bottom i) (R.top i) (R.cell i).H (R.mobile i) := by
  unfold bottom top mobile
  split
  · rename_i h
    apply Cell.terminal_product
    cases e : R.choice i with
    | none => simp [e] at h
    | some p =>
      simp only [cell,e]
      exact (B.partition _ (R.belongs i hi)).terminal _ (R.some_mem hi e)
  · exact (R.cell i).central_product

theorem higher_fixed (hi : i ∈ S) {t : ℕ} (ht : (R.cell i).At t) :
    (higher H (R.band i) t).card ≤ R.above i := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨Cell.H_active (R.cell i).lo_at (R.higher_subset hi ht hx),
    (mem_filter.mp hx).2⟩

theorem has_factor (hi : i ∈ S) :
    ∃ F : MaskInduction.Factor, F.H = persistent H (R.cell i).H := by
  obtain ⟨x,hx,_⟩ := B.occupied _ (R.belongs i hi)
  exact factor_exists _ ⟨⟨x,(R.inside hi).persistent hx⟩⟩

end Selection

inductive Mode where
  | discarded
  | padded
  | weighted
  | recursive
deriving DecidableEq

variable {R : Selection B S}

structure Schedule (R : Selection B S) where
  ids : Finset ℕ
  ideals : ℕ → Finset (Finset H.carrier)
  index : ℕ → ℕ
  positive : ∀ i, 1 ≤ index i
  factor : ℕ → MaskInduction.Factor
  mode : ℕ → Mode

namespace Schedule

variable (Z : Schedule R)

def scale (i : ℕ) : ℕ := 2 ^ (Z.index i)

theorem large (i : ℕ) : 2 ≤ Z.scale i :=
  (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (Z.positive i))

theorem large_sq (i : ℕ) : 2 ≤ (Z.scale i)^2 :=
  (Z.large i).trans (Nat.le_self_pow (by decide) _)

def padding (i : ℕ) := if Z.mode i = .padded then R.pad i else 1

def grid (i : ℕ) := movingGrid H (R.bottom i) (R.mobile i) (Z.scale i)
  (Z.padding i) (Z.large_sq i)

def slots (i : ℕ) := productSlots (Z.grid i) H (R.bottom i) (R.mobile i) (Z.ideals i)

def atId (i : ℕ) : Piece := ⟨Z.factor i, (Z.grid i).base, Z.slots i, (Z.grid i).test⟩

def group (m : Mode) := Z.ids.filter fun i => Z.mode i = m

def errors : Charges H :=
  ⟨Z.ids, Z.index, fun i => 1 + R.pad i, R.mobile⟩

def padded : Charges H :=
  ⟨Z.group .padded, R.above, fun i => 1 + R.pad i, R.mobile⟩

def family (m : Mode) : Family := ⟨Z.group m, Z.atId⟩

def allocation : Allocation H :=
  ⟨Z.ideals, Z.errors, Z.padded, Z.family .weighted, Z.family .recursive,
    filter_subset _ _, filter_subset _ _, filter_subset _ _⟩

theorem grid_base (i : ℕ) :
    (Z.grid i).base = ⟨H.rank (R.bottom i), WeightedPoset.mass H.weight (R.mobile i) + 1⟩ :=
  full_moving _ _ _

theorem charge_length (i : ℕ) :
    (Z.grid i).base.n + (Z.grid i).pad ≤ 2 * (Z.errors.fixed i + Z.errors.mass i) := by
  rw [Z.grid_base]
  change WeightedPoset.mass H.weight (R.mobile i) + 1 + Z.padding i ≤
    2 * (1 + R.pad i + WeightedPoset.mass H.weight (R.mobile i))
  unfold padding
  split <;> omega

def length (i : ℕ) := (Z.grid i).base.n

/-- The terminal stopping conditions for the two unpadded estimates. -/
def UnpaddedAt (i : ℕ) :=
  (R.choice i).isSome = true ∧ ((Z.scale i:ℝ)^(0.2:ℝ) ≤ Z.length i)

/-- A clean estimate on fixed windows, the assignment count and the
    remaining numerical bound on the step loss for the padded case. -/
def PaddedAt (θ : Params) (c : Scale) (P : Profile) (b : Bool) (T : Finset ℤ) (i : ℕ) :=
  (Z.scale i:ℝ)^(0.09:ℝ) ≤ R.pad i ∧ R.pad i ≤ (Z.scale i)^2 ∧
    ∃ (N : ℕ) (s : Scale) (M E : ℝ), N ≤ LevelProduct.J (R.cell i).H ∧
      (Z.ideals i).card ≤ N * (projected (R.mobile i) (Z.ideals i)).card ∧
      CleanTerms (Z.factor i) θ c s M E T P b (Z.grid i).test (Z.slots i)
        N (R.pad i) (R.above i)

/-- Every condition is local to an assigned product, apart from
    coverage of the retained ideals. The two power bounds in the
    weighted case are the small step and the lower band threshold. -/
structure Valid (Z : Schedule R) (θ : Params) (c : Scale) (P : Profile) (b : Bool)
    (T : Finset ℤ) (E : Exceptions) (w : Signs) : Prop where
  used : Z.ids ⊆ S
  covered : E.kept H c.K w ⊆ Z.ids.biUnion Z.ideals
  nonempty : ∀ i ∈ Z.ids, (Z.ideals i).Nonempty
  belongs : ∀ i ∈ Z.ids, ∀ K ∈ Z.ideals i,
    K ∈ interval (R.bottom i) (R.top i) ∧ (R.cell i).At K.card
  actual : ∀ i ∈ Z.ids, (Z.factor i).H = persistent H (R.cell i).H
  band : ∀ i ∈ Z.ids, R.band i ≤ Z.index i
  eligible : ∀ i ∈ Z.ids, (Z.scale i:ℝ)^(-0.001:ℝ) ≤ decay (sigma θ) T.card
  light : ∀ i ∈ Z.ids, ∀ J ∈ Z.ideals i, activeMass H J ≤ (Z.scale i)^2/2
  small : ∀ i ∈ Z.ids, ∀ J ∈ Z.ideals i,
    (LevelProduct.J (U H.carrier J.card) : ℝ) ≤ (Z.scale i:ℝ)^(0.0005:ℝ)
  good : ∀ i ∈ Z.ids, ∀ J ∈ Z.ideals i, GoodSite P T b w 0 (center H J) (Z.scale i)
  discarded : ∀ i ∈ Z.ids, Z.mode i = .discarded →
    (Z.length i:ℝ) ≤ (Z.scale i:ℝ)^(0.2:ℝ) ∧
      (Z.scale i:ℝ)^(0.95:ℝ) ≤ (1 + R.pad i : ℕ)
  padded : ∀ i ∈ Z.ids, Z.mode i = .padded → Z.PaddedAt θ c P b T i
  recursive : ∀ i ∈ Z.ids, Z.mode i = .recursive →
    Z.UnpaddedAt i ∧ (Z.factor i).l < c.threshold
  weighted : ∀ i ∈ Z.ids, Z.mode i = .weighted →
    Z.UnpaddedAt i ∧ c.threshold ≤ (Z.factor i).l ∧
    ((Z.factor i).d:ℝ) ≤ (Z.scale i:ℝ)^(0.06:ℝ) ∧
    (Z.scale i:ℝ)^(0.96:ℝ) ≤ (2:ℝ)^(R.band i)

variable {Z}

theorem scale_large (Z : Schedule R) (i : ℕ) : 1 < (Z.scale i:ℝ) := by
  exact_mod_cast Z.large i

theorem UnpaddedAt.nonempty (h : Z.UnpaddedAt i) : (R.mobile i).Nonempty := by
  have hn : 1 < (Z.length i:ℝ) :=
    (Real.one_lt_rpow (Z.scale_large i) (show 0 < (0.2:ℝ) by norm_num)).trans_le h.2
  by_contra he
  rw [length,Z.grid_base] at hn
  simp [not_nonempty_iff_eq_empty.mp he, WeightedPoset.mass] at hn

theorem UnpaddedAt.lower (h : Z.UnpaddedAt i) :
    (Z.scale i:ℝ)^(0.09:ℝ) ≤ (Z.grid i).base.n :=
  (Real.rpow_le_rpow_of_exponent_le (Z.scale_large i).le (by norm_num)).trans h.2

theorem Valid.chosen (h : Z.Valid θ c P b T E w) (hi : i ∈ Z.ids) :
    Chosen H (R.bottom i) (R.top i) (R.cell i).H (R.mobile i) (Z.ideals i) :=
  ⟨R.factor (h.used hi), fun _ hj => (h.belongs _ hi _ hj).1, h.nonempty _ hi,
    fun _ hj => Cell.H_active (h.belongs _ hi _ hj).2⟩

theorem Valid.tested (h : Z.Valid θ c P b T E w) (hi : i ∈ Z.ids)
    (ha : H.Admissible I.l I.n (masked T b w)) (ht : 0 ∈ T) (hm : Z.mode i ≠ .discarded) :
    Tested H (R.bottom i) (R.top i) (R.cell i).H (R.mobile i)
      (Z.ideals i) I (Z.grid i) (Z.scale i) 0 T P b w := by
  refine ⟨h.chosen hi, ha, rfl, rfl, ?_, ?_, ht, h.light i hi, h.small i hi, h.good i hi⟩
  · change Z.padding i ≤ (Z.scale i)^2
    unfold padding
    split
    · rename_i hp
      exact (h.padded i hi hp).2.1
    · exact (show 1 ≤ 2 by decide).trans (Z.large_sq i)
  have hl : (Z.scale i:ℝ)^(0.09:ℝ) ≤ ((Z.grid i).limit : ℝ) := by
    change _ ≤ (((Z.scale i)^2:ℕ) : ℝ)
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (Z.scale_large i).le (by norm_num)
  unfold Grid.length
  split
  · cases e : Z.mode i with
    | discarded => exact (hm e).elim
    | padded =>
      have hb : (Z.scale i:ℝ)^(0.09:ℝ) ≤ ((Z.padding i):ℝ) := by
        simpa only [padding,e,if_true] using (h.padded i hi e).1
      exact hb.trans (Nat.cast_le.mpr (le_max_right _ _))
    | recursive => exact (h.recursive i hi e).1.lower.trans (Nat.cast_le.mpr (le_max_left _ _))
    | weighted => exact (h.weighted i hi e).1.lower.trans (Nat.cast_le.mpr (le_max_left _ _))
  · exact hl

theorem Valid.geometry (h : Z.Valid θ c P b T E w) (hc : 6 ≤ c.C)
    (m : Mode) (hne : m ≠ .padded)
    (hu : ∀ i ∈ Z.ids, Z.mode i = m → Z.UnpaddedAt i) :
    R.Geometry (Z.family m) c := by
  have hp (i : ℕ) (hi : i ∈ (Z.family m).ids) : i ∈ Z.ids ∧ Z.mode i = m :=
    mem_filter.mp hi
  have hq (i : ℕ) (hi : i ∈ (Z.family m).ids) : Z.UnpaddedAt i :=
    hu i (hp i hi).1 (hp i hi).2
  refine ⟨fun i hi => h.used (hp i hi).1, fun i hi => (hq i hi).1,
    fun i hi => h.actual i (hp i hi).1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change (Z.grid i).base = _
    rw [Z.grid_base]
    simp only [Selection.bottom, Selection.mobile, (hq i hi).1, if_true]
    rfl
  · intro i hi
    have h₁ := (hq i hi).nonempty
    simpa only [Selection.mobile, (hq i hi).1, if_true] using h₁
  · intro i hi
    have hs : (Z.grid i).used (Z.slots i) := Grid.uses rfl _
    apply hs.cover _ hc
    have h₁ : Z.padding i = 1 := if_neg ((hp i hi).2.trans_ne hne)
    change Z.padding i ≤ (Z.grid i).base.n
    rw [h₁]
    exact (Z.grid i).positive
  intro i hi j _
  exact (Z.grid i).length_pos

theorem Valid.span (h : Z.Valid θ c P b T E w) (hi : i ∈ Z.ids)
    (hw : Z.mode i = .weighted) :
    (Z.factor i).d < 2^(R.band i + 1) ∧
      (Z.factor i).z * (Z.factor i).d ≤ Z.length i := by
  obtain ⟨hu,_,hd,hg⟩ := h.weighted i hi hw
  have hp := Z.scale_large i
  have hz : ((Z.factor i).z:ℝ) ≤ (Z.scale i:ℝ)^(0.0005:ℝ) := by
    rw [Factor.z,h.actual i hi,supp_persistent]
    exact ((h.chosen hi).support_small (h.light i hi) (h.small i hi)).1.small
  constructor
  · have h₁ := hd.trans ((Real.rpow_le_rpow_of_exponent_le hp.le
      (show (0.06:ℝ) ≤ 0.96 by norm_num)).trans hg)
    have h₂ : (Z.factor i).d ≤ 2^(R.band i) := by exact_mod_cast h₁
    exact h₂.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hh := mul_le_mul hz hd (Nat.cast_nonneg _) (by positivity)
  rw [← Real.rpow_add (zero_lt_one.trans hp)] at hh
  have h₁ := hh.trans ((Real.rpow_le_rpow_of_exponent_le hp.le
    (show (0.0005:ℝ)+0.06 ≤ 0.2 by norm_num)).trans hu.2)
  exact_mod_cast h₁

theorem Valid.step (h : Z.Valid θ c P b T E w) (hi : i ∈ Z.ids)
    (ha : H.Admissible I.l I.n (masked T b w)) (ht : 0 ∈ T) (hw : Z.mode i = .weighted) :
    (Z.factor i).d ≤ (Z.grid i).length := by
  have hl := (h.tested hi ha ht (by simp [hw])).lower
  have hd := (h.weighted i hi hw).2.2.1
  exact Nat.cast_le.mp (hd.trans ((Real.rpow_le_rpow_of_exponent_le (Z.scale_large i).le
    (by norm_num)).trans hl))

theorem Valid.unpadded (h : Z.Valid θ c P b T E w) (hi : i ∈ Z.ids)
    (ha : H.Admissible I.l I.n (masked T b w)) (ht : 0 ∈ T) (hc : 12 ≤ c.C)
    (hm : Z.mode i ≠ .discarded) :
    ((Z.ideals i).card : ℝ) ≤ c.C * decay (sigma θ) T.card * Z.errors.item errorRate i +
      (Z.atId i).tests P b T := by
  exact (h.tested hi ha ht hm).unpadded (h.eligible i hi) Z.errors rfl hc
    (Z.charge_length i) (Z.atId i) (h.actual _ hi) rfl rfl

theorem Valid.charge (h : Z.Valid θ c P b T E w) (hi : i ∈ Z.ids)
    (ha : H.Admissible I.l I.n (masked T b w)) (ht : 0 ∈ T) (hc : 12 ≤ c.C) :
    ((Z.ideals i).card:ℝ) ≤ Z.allocation.price θ c (weightedRate θ) P b T i := by
  have he : Z.allocation.price θ c (weightedRate θ) P b T i =
      c.C * decay (sigma θ) T.card * (Z.errors.item errorRate i +
        if Z.mode i = .padded then Z.padded.item (weightedRate θ) i else 0) +
      (if Z.mode i = .weighted then (Z.atId i).tests P b T else 0) +
      (if Z.mode i = .recursive then (Z.atId i).tests P b T else 0) := by
    simp only [Allocation.price, allocation, Schedule.padded, family, group, mem_filter, hi,
      true_and, Family.item]
  rw [he]
  cases e : Z.mode i with
  | discarded =>
    obtain ⟨hr,hp⟩ := h.discarded i hi e
    rw [length,Z.grid_base] at hr
    simp only [Nat.cast_add, Nat.cast_one] at hr
    simp only [reduceCtorEq,if_false, add_zero]
    exact (h.chosen hi).discard (h.small i hi) ((by decide : 1 ≤ 2).trans (Z.large i))
      hr Z.errors rfl (h.eligible i hi) (le_trans (by norm_num) hc) hp
  | padded =>
    obtain ⟨_,_,N,s,M,E',hn,hm,hterms⟩ := h.padded i hi e
    simp only [reduceCtorEq,if_false,if_true, add_zero]
    exact (h.tested hi ha ht (by simp [e])).padded hn hm (h.eligible i hi)
      Z.errors Z.padded rfl hc (Z.charge_length i) (Z.charge_length i)
      (h.actual i hi) hterms
  | weighted =>
    simpa only [reduceCtorEq,if_false,if_true, add_zero] using
      h.unpadded hi ha ht hc (by simp [e])
  | recursive =>
    simpa only [reduceCtorEq,if_false,if_true, add_zero] using
      h.unpadded hi ha ht hc (by simp [e])

/-- Construct all the products and prices of the induction from a valid
    band assignment. -/
theorem Valid.products (h : Z.Valid θ c P b T E w)
    (ha : H.Admissible I.l I.n (masked T b w)) (ht : 0 ∈ T) (hc : 12 ≤ c.C) :
    Products Z.allocation R θ c (weightedRate θ) T P b E w := by
  have h₆ := (show (6:ℝ) ≤ 12 by norm_num).trans hc
  refine ⟨h.covered, fun _ hi => h.charge hi ha ht hc, h.used, ?_, ?_,
    h.geometry h₆ .recursive (by decide) (fun _ hi he => (h.recursive _ hi he).1),
    ?_, h.geometry h₆ .weighted (by decide) (fun _ hi he => (h.weighted _ hi he).1),
    ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨R.mobile_le i, show 1 + R.pad i ≤ 1 + 2*R.pad i by omega, h.band _ hi⟩
  · intro i hi
    have hm : i ∈ Z.ids := (mem_filter.mp hi).1
    exact ⟨R.mobile_le i, show 1 + R.pad i ≤ 1 + 2*R.pad i by omega,
      fun _ hu => R.higher_fixed (h.used hm) hu⟩
  · intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact (h.recursive i hi he).2
  · intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact (h.weighted i hi he).2.1
  · intro i hi _ _
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact h.step hi ha ht he
  intro i hi _
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  exact h.span hi he

end Schedule

/-- The deterministic band assignment suffices on any complete set
    of cells and any enumeration of their products. -/
def Assign (θ : Params) (c : Scale) (d : ℕ) (P : Profile) (b : Bool) (T : Finset ℤ)
    (I : Window) (E : Exceptions) : Prop :=
  ∀ w (H : Candidate), H.Admissible I.l I.n (masked T b w) →
    ∀ B : Cells H d, B.Complete → ∀ (S : Finset ℕ) (R : Selection B S),
      (∀ i ∈ B.ids, ∀ p ∈ B.options i, ∃ k ∈ S, R.parent k = i ∧ R.choice k = p) →
      ∃ Z : Schedule R, Z.Valid θ c P b T E w

open PilotRegular

structure LocalEstimates (θ : Params) (c : Scale) (d : ℕ) (D : Finset ℤ)
    (P : Profile) (G : Profile → ℝ) (b : Bool) : Prop where
  progressions : Progressions θ c D P (orbit G P) b
  exposed : Exposed θ c D P b
  removal : ∀ I : Window, ∀ T : Finset ℤ, I.valid D T →
    c.cutoff < I.n → ¬ HasRun T c.K →
      ∃ E : Exceptions, E.Local θ c I T P (orbit G P) b ∧ Assign θ c d P b T I E

theorem LocalEstimates.terminal {G : Profile → ℝ} (h : LocalEstimates θ c d D P G b)
    (hd : 1 ≤ d) (hc : 12 ≤ c.C) :
    TerminalInputs θ c d (weightedRate θ) D P G b := by
  refine ⟨h.progressions,h.exposed,?_⟩
  intro I T hi hl hn
  obtain ⟨E,he,ha⟩ := h.removal I T hi hl hn
  refine ⟨E,he,?_⟩
  intro w H hH
  obtain ⟨B,hB⟩ := complete_cells H hd
  obtain ⟨S,R,hR⟩ := complete_selection B
  obtain ⟨Z,hZ⟩ := ha w H hH B hB S R hR
  exact ⟨B,S,R,Z.allocation,hZ.products hH hi.1 hc⟩

/-- Finite transfer with the sign estimates and band assignment as
    hypotheses. This uses the pilot weight, switch partitions, window
    construction, packing and length induction above. -/
theorem transfer_of_levels {ε α : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 1 ≤ d) (hc : 21172 ≤ c.C) (hh : 2 + 96 * (d : ℝ) ≤ c.C)
    (h : ∀ n : ℕ, ∃ R ≥ n, ∀ (X : Pilot) (b : Bool),
      X.Stationary → InRange θ X → Tests ε α θ R b X →
      ∃ J : Finset ℕ, (∀ j ∈ J, θ.c0 ≤ (2 : ℝ)^j) ∧
        ∀ ω ∈ X.support, LocalEstimates θ c d (sites 0 (n+1)) (X.profile ω)
          (cost ((DefectSystem.mk ε α θ R b he he').weight J) (r₀ θ)) b) :
    TransferAt ε α θ := by
  apply GeometricHypotheses.transfer
  have hr : 0 < weightedRate θ := div_pos (rho_pos θ) (by norm_num)
  refine ⟨he,he',c,d,weightedRate θ,hr,hc,hh,?_⟩
  intro n
  obtain ⟨R,hR,hX⟩ := h n
  refine ⟨R,hR,?_⟩
  intro X b hs hv hw
  obtain ⟨J,hJ,hp⟩ := hX X b hs hv hw
  exact ⟨J,hJ,fun ω hω => (hp ω hω).terminal hd ((by norm_num : (12:ℝ) ≤ 21172).trans hc)⟩

#print axioms Schedule.Valid.products
#print axioms LocalEstimates.terminal
#print axioms transfer_of_levels
end MaskInduction
