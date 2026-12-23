import SentinelGridRates
import SentinelGridRecords
import SentinelGridBins

/-!
# Dyadic labels and test budgets for finite records

A frequency input is precisely a pair of the dyadic index and the
projected slow letter. It is shared by all tests with that pair, even
across scales and lengths. Two small bit allowances bound the number
of completions and the number of slow records through a full letter.
The selected positions are charged separately. The grid size is
exactly the one required by the common dyadic denominator.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset Real
open scoped Classical

variable {W D V : Type} {a L : ℝ} {C m : ℕ}

def dyadic (L : ℝ) : Grid where
  ell := index L
  h m := exponent (index L m)
  t m := probes m (index L m)

def digits (C : ℕ) (v : ℕ × V) := meshBits C v.1

abbrev Sample (C : ℕ) (V : Type) := Draw (digits (V := V) C)

def frequency (X : Sample C V) (i : ℕ) (v : V) : ℝ :=
  theta (2^i) (2^exponent i) (2^meshBits C i) (X (i,v)).val

def aux (X : Sample C V) (i : ℕ) (v : V) (x : ℝ) : ℤ :=
  bin (2^i) (2^exponent i) (2^meshBits C i) (X (i,v)).val x

theorem aux_formula (X : Sample C V) (i : ℕ) (v : V) (x : ℝ) :
    aux X i v x =
      ⌊(2:ℝ)^exponent i * Int.fract (frequency X i v * GeoLabel.gridRound ((2:ℝ)^i) x)⌋ := by
  simp only [aux,bin,frequency,Nat.cast_pow,Nat.cast_ofNat]

theorem mesh_identity (hC : 2 ≤ C) (i : ℕ) :
    i + exponent i + meshBits C i = C * i := by
  have he : exponent i ≤ i := by
    by_cases h : i = 0
    · simp [h,exponent]
    · exact (exp_range (Nat.pos_of_ne_zero h)).2
  have hl := Nat.mul_le_mul_right i hC
  unfold meshBits
  omega

theorem frequency_grid (hC : 2 ≤ C) (X : Sample C V) (i : ℕ) (v : V) :
    0 ≤ frequency X i v ∧
      frequency X i v < 1 / ((2:ℝ)^i * 2^exponent i) ∧
      frequency X i v = (X (i,v)).val / ((2:ℝ)^(C*i)) := by
  have hu := theta_mem (Nat.two_pow_pos i) (Nat.two_pow_pos (exponent i)) (X (i,v)).isLt
  refine ⟨hu.1,?_,?_⟩
  · simpa only [frequency,digits,Nat.cast_pow,Nat.cast_ofNat] using hu.2
  · unfold frequency theta
    push_cast
    rw [← pow_add,← pow_add,mesh_identity hC]

namespace Table
variable (A : Table W D V)

def indexed (L : ℝ) : Table W D (ℕ × V) where
  scale := A.scale
  letters := A.letters
  key m u := (index L m,A.key m u)

theorem mem_keys {w : W} {v : V} :
    v ∈ A.keys w ↔ ∃ u ∈ A.letters w, A.key (A.scale w) u = v := mem_image

theorem level_of_key {w : W} {v : ℕ × V} (h : v ∈ (A.indexed L).keys w) :
    v.1 = index L (A.scale w) := by
  obtain ⟨u,_,rfl⟩ := ((A.indexed L).mem_keys).mp h
  rfl

theorem ready (hL : 8 ≤ L) (hC : 4*L ≤ C)
    (hg : ∀ w, Regime a L (A.scale w)) (hl : ∀ w, (A.letters w).card ≤ A.scale w) :
    (A.indexed L).Ready (dyadic L) (digits C) := by
  refine ⟨fun w => (hg w).large,hl,fun w => (exp_range (index_pos L (A.scale w))).1,?_,
    fun w => probes_enough _ (index_pos L (A.scale w)),fun w => (hg w).few (by linarith)⟩
  intro w v hv
  rw [digits,A.level_of_key hv]
  exact ((hg w).mesh hL hC).2

variable [Fintype W] [DecidableEq D]

theorem mem_completions {v : V} {u : D} :
    u ∈ A.completions v m ↔
    u ∈ (univ.filter (fun w => A.scale w = m)).biUnion A.letters ∧ A.key m u = v :=
  mem_filter

theorem indexed_completions (L : ℝ) (v : ℕ × V) (m : ℕ) :
    (A.indexed L).completions v m ⊆ A.completions v.2 m := by
  intro u hu
  obtain ⟨hx,he⟩ := ((A.indexed L).mem_completions).mp hu
  exact A.mem_completions.mpr ⟨hx,congrArg Prod.snd he⟩

end Table

theorem Regime.expenditure (g : Regime a L m) (hL : 0 < L) {u B : ℕ}
    (hc : (u:ℝ) ≤ (2:ℝ)^((m:ℝ)/4000))
    (hb : (B:ℝ) ≤ (2:ℝ)^((m:ℝ)/4000)) :
    u * B * m^(probes m (index L m)) ≤ 2^(m/1000) := by
  have h₁ : (4096:ℝ) ≤ m := by exact_mod_cast g.large
  have h₂ : (m:ℝ) < ((m/1000:ℕ):ℝ) * 1000 + 1000 := by
    exact_mod_cast (show m < m/1000*1000+1000 by omega)
  have ht := g.tuple_cost hL
  have he := mul_le_mul (mul_le_mul hc hb (by positivity) (by positivity)) ht
    (by positivity) (by positivity)
  rw [← rpow_add (by norm_num : (0:ℝ) < 2),
    ← rpow_add (by norm_num : (0:ℝ) < 2)] at he
  have hh : (u:ℝ) * B * (m:ℝ)^(probes m (index L m)) ≤ (2:ℝ)^(m/1000:ℕ) := by
    rw [← rpow_natCast (2:ℝ) (m/1000)]
    exact he.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h₁,h₂]))
  exact_mod_cast hh

namespace Table
variable [Fintype W] [DecidableEq D] (A : Table W D V)

/-- The two Section 13 counts needed by the auxiliary construction. -/
structure Counts (M : ℕ) : Prop where
  through : ∀ m ≥ M, ∀ u, ((A.through u m).card:ℝ) ≤ (2:ℝ)^((m:ℝ)/4000)
  completions : ∀ m ≥ M, ∀ v, ((A.completions v m).card:ℝ) ≤ (2:ℝ)^((m:ℝ)/4000)

theorem budget {M : ℕ} (hL : 0 < L)
    (hg : ∀ w, Regime a L (A.scale w)) (hl : ∀ w, M ≤ A.scale w)
    (hc : A.Counts M) :
    (A.indexed L).Budget (dyadic L) := by
  rintro m ⟨w,rfl⟩ v
  let B := ⌊(2:ℝ)^((A.scale w:ℝ)/4000)⌋₊
  refine ⟨B,fun u => Nat.le_floor (hc.through _ (hl w) u),?_⟩
  refine (hg w).expenditure hL ?_ (Nat.floor_le (by positivity))
  exact (Nat.cast_le.mpr (card_le_card (A.indexed_completions L v _))).trans
    (hc.completions _ (hl w) _)

end Table

#print axioms aux_formula
#print axioms frequency_grid
#print axioms Table.ready
#print axioms Regime.expenditure
#print axioms Table.budget

end SentinelGrid
