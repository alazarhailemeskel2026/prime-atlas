import PairProfile

/-!
# Paired growth rate

The supremum is over all rational prefix tests, with the common
endpoint paid for once. Bounds on complete words give a finite
supremum. The rate is the same for rank colorings and for arbitrary
colorings, as in Uyar's paired formulation.
-/

set_option autoImplicit false
noncomputable section
open Finset LinearWord Filter
open scoped Classical Topology
namespace Erdos1183.Pair

def rates : Set ℝ :=
  {r | ∃ m x y : ℕ, 0 < y ∧ PrefixBound m x y ∧ r = (x:ℝ)/y}

def η : ℝ := sSup rates

def Bounded : Prop := ∃ C : ℕ, ∀ n : ℕ, byRank n ≤ C*(n+1)

theorem rank_mem {n : ℕ} (hn : 0 < n) :
    (((byRank n:ℝ)-1)/n) ∈ rates := by
  have h := (bounds n).1.trans (bounds n).2
  refine ⟨n,byRank n-1,n,hn,full_prefix hn,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ byRank n),Nat.cast_one]

theorem lower {r a : ℝ} (hr : r ∈ rates) (ha : a < r) :
    ∀ᶠ n : ℕ in atTop, a < (paired n:ℝ)/n := by
  obtain ⟨m,x,y,hy,h,rfl⟩ := hr
  obtain ⟨L,hL⟩ := move_bound h
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hp := sub_pos.mpr ((lt_div_iff₀ hy').mp ha)
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((x:ℝ)*L / ((x:ℝ)-a*y)))] with n hn hn'
  have h₁ : (x:ℝ)*n+y ≤ y*(paired n:ℝ)+x*(L:ℝ) := by exact_mod_cast hL n
  have h₂ := (div_lt_iff₀ hp).mp hn'
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  exact lt_of_mul_lt_mul_left (by linarith only [h₁,h₂,hy'] :
    (y:ℝ)*(a*n) < y*(paired n:ℝ)) hy'.le

theorem bdd (hb : Bounded) : BddAbove rates := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨2*(C:ℝ),?_⟩
  intro r hr
  by_contra! h
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and (lower hr h)).exists
  have hu : paired n ≤ 2*C*n := by
    refine ((bounds n).2.trans (hC _)).trans ?_
    rw [Nat.mul_comm 2 C,Nat.mul_assoc]
    exact Nat.mul_le_mul_left C (by omega)
  have ht : (paired n:ℝ) ≤ 2*(C:ℝ)*n := by exact_mod_cast hu
  exact ht.not_gt ((lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hn')

theorem one_le (hb : Bounded) : 1 ≤ η := by
  have h := (bounds 1).1.trans (bounds 1).2
  have h' : (2:ℝ) ≤ byRank 1 := by exact_mod_cast h
  refine le_trans ?_ (le_csSup (bdd hb) (rank_mem (n := 1) Nat.zero_lt_one))
  rw [Nat.cast_one,div_one]
  linarith

theorem rank_upper (hb : Bounded) {n : ℕ} (hn : 0 < n) :
    (byRank n:ℝ) ≤ η*n+1 := by
  have h : ((byRank n:ℝ)-1)/n ≤ η := le_csSup (bdd hb) (rank_mem hn)
  exact sub_le_iff_le_add.mp ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mp h)

theorem tail_lower {a : ℝ} (ha : a < η) :
    ∀ᶠ n : ℕ in atTop, a < (paired n:ℝ)/n := by
  obtain ⟨r,hr,hh⟩ := exists_lt_of_lt_csSup
    (show rates.Nonempty from ⟨_,rank_mem (n := 1) Nat.zero_lt_one⟩) ha
  exact lower hr hh

theorem tail_upper (hb : Bounded) {b : ℝ} (h : η < b) :
    ∀ᶠ n : ℕ in atTop, (byRank n:ℝ)/n < b := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/(b-η)))] with n hn ht
  have ht' := (div_lt_iff₀ (sub_pos.mpr h)).mp ht
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr
  linarith only [rank_upper hb hn,ht']

theorem divided (n : ℕ) : (paired n:ℝ)/n ≤ (byRank n:ℝ)/n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (bounds n).2) (Nat.cast_nonneg _)

theorem paired_limit (hb : Bounded) :
    Tendsto (fun n : ℕ => (paired n:ℝ)/n) atTop (𝓝 η) ∧
    Tendsto (fun n : ℕ => (byRank n:ℝ)/n) atTop (𝓝 η) := by
  constructor
  · refine tendsto_order.2 ⟨fun _ h => tail_lower h,fun _ h => ?_⟩
    exact (tail_upper hb h).mono fun n hn => (divided n).trans_lt hn
  · refine tendsto_order.2 ⟨fun _ h => ?_,fun _ h => tail_upper hb h⟩
    exact (tail_lower h).mono fun n hn => hn.trans_le (divided n)

#print axioms rank_upper
#print axioms paired_limit
end Erdos1183.Pair
