import MatrixProbMinor

/-!
# Matrix differences at two sites of an actual word

These statements work for signed offsets from an arbitrary anchor.
The displacement bin is independent of the anchor time. The possible
corrections are bounded uniformly in the displacement and the matrix
resolution. Equal observed z-bins then constrain the residue of the
row difference to the short interval used in the good-index count.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb

theorem tick_residual (q : Grid) (i j : ℤ) :
    |(q.ticks j : ℝ) - q.ticks i - ((j-i : ℤ) : ℝ)*q.d| ≤ 1 := by
  rw [Grid.ticks,Grid.ticks,Int.cast_sub]
  have a := Int.floor_le (q.a + i * q.d)
  have b := Int.lt_floor_add_one (q.a + i * q.d)
  have c := Int.floor_le (q.a + j * q.d)
  have d := Int.lt_floor_add_one (q.a + j * q.d)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scalar_delta (q : Grid) (i j : ℤ) {u : ℝ} (hu : |u| ≤ 1) :
    let a := ⌊u * q.ticks j⌋ - ⌊u * q.ticks i⌋ - ⌊u * ((j-i : ℤ)*q.d)⌋;
    -1 ≤ a ∧ a ≤ 2 := by
  have hb := mul_le_mul hu (tick_residual q i j) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at hb
  have hf (x : ℝ) := Int.floor_le x
  have hg (x : ℝ) := Int.lt_floor_add_one x
  let x : ℝ := u * q.ticks j
  let y : ℝ := u * q.ticks i
  let z : ℝ := u * ((j-i : ℤ)*q.d)
  have hv : |x-y-z| ≤ 1 := by
    simpa only [x,y,z,mul_sub,mul_assoc] using hb
  obtain ⟨hl,hr⟩ := abs_le.mp hv
  have he : (-2:ℝ) < (⌊x⌋ : ℝ) - ⌊y⌋ - ⌊z⌋ ∧ (⌊x⌋ : ℝ) - ⌊y⌋ - ⌊z⌋ < 3 :=
    ⟨by linarith [hg x,hf y,hf z],by linarith [hf x,hg y,hg z]⟩
  have he' : -2 < ⌊x⌋ - ⌊y⌋ - ⌊z⌋ ∧ ⌊x⌋ - ⌊y⌋ - ⌊z⌋ < 3 := by exact_mod_cast he
  change -1 ≤ ⌊x⌋ - ⌊y⌋ - ⌊z⌋ ∧ ⌊x⌋ - ⌊y⌋ - ⌊z⌋ ≤ 2
  omega

/-- A deterministic correction list of size at most 28. -/
theorem correction (q : Grid) (i j : ℤ) {u : ℝ} (hu : |u| ≤ 1) {P : ℕ}
    (hp : 0 < P) :
    q.cell P u j - q.cell P u i - ⌊u * ((j-i : ℤ)*q.d)⌋ % (P : ℤ) ∈ errors P := by
  let x := ⌊u * q.ticks j⌋
  let y := ⌊u * q.ticks i⌋
  let z := ⌊u * ((j-i : ℤ)*q.d)⌋
  let p : ℤ := P
  let a := x - y - z
  let b := -(x / p) + y / p + z / p
  have ha : -1 ≤ a ∧ a ≤ 2 := scalar_delta q i j hu
  have he : x%p - y%p - z%p = a + p*b := by
    dsimp [a,b]
    rw [Int.emod_def,Int.emod_def,Int.emod_def]
    ring
  have hp' : 0 < p := Int.natCast_pos.mpr hp
  have bounds (v : ℤ) := And.intro (Int.emod_nonneg v hp'.ne') (Int.emod_lt_of_pos v hp')
  have he1 : p * (-2) ≤ p*b ∧ p*b ≤ p*1 := by
    have h1 := bounds x
    have h2 := bounds y
    have h3 := bounds z
    omega
  have hb : -2 ≤ b ∧ b ≤ 1 :=
    ⟨le_of_mul_le_mul_left he1.1 hp',le_of_mul_le_mul_left he1.2 hp'⟩
  exact mem_image.mpr ⟨(a,b),mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr hb⟩,he.symm⟩

theorem small_of_bin (S : Scale) {x y : ℤ}
    (h : bin S.F S.Q x = bin S.F S.Q y) :
    x % (S.Q : ℤ) - y % (S.Q : ℤ) ≤ ((S.Q / S.F : ℕ) : ℤ) := by
  rw [reduced_bin S.fpos S.qpos,reduced_bin S.fpos S.qpos] at h
  let a := x % (S.Q : ℤ)
  let b := y % (S.Q : ℤ)
  have ha := Int.lt_floor_add_one (units S.F S.Q a)
  rw [show ⌊units S.F S.Q a⌋ = ⌊units S.F S.Q b⌋ from h] at ha
  have hb := Int.floor_le (units S.F S.Q b)
  have hu : units S.F S.Q a - units S.F S.Q b ≤ 1 := by linarith
  have hq : (0:ℝ) < S.Q := by exact_mod_cast S.qpos
  rw [units,units,← mul_sub,div_mul_eq_mul_div,div_le_iff₀ hq,one_mul,mul_comm] at hu
  rw [Int.natCast_ediv,Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr S.fpos)]
  change (a - b) * (S.F : ℤ) ≤ S.Q
  exact_mod_cast hu

theorem near_of_bin (S : Scale) {x y : ℤ}
    (h : bin S.F S.Q x = bin S.F S.Q y) :
    (x - y) % (S.Q : ℤ) ∈ nearSet S := by
  let q := (S.Q : ℤ)
  have hl := small_of_bin S h.symm
  have hr := small_of_bin S h
  refine mem_image.mpr ⟨x % q - y % q, mem_Icc.mpr ⟨?_,hr⟩,?_⟩
  · dsimp [q]
    omega
  · exact ((Int.mod_modEq x q).sub (Int.mod_modEq y q)).eq

variable {σ : Type*} (M : Sample σ) (S : Scale)

/-- The unrounded displacement bin at an arbitrary signed gap. -/
def matrix (r : ℤ) (a l : σ) : ℤ :=
  ⌊M.zeta a l * (r * M.grid.d)⌋ % (S.P : ℤ)

theorem matrix_entry (r : ℤ) : Entry S (matrix M S r) := by
  intro i j
  exact ⟨Int.emod_nonneg _ (Int.natCast_pos.mpr S.ppos).ne',
    Int.emod_lt_of_pos _ (Int.natCast_pos.mpr S.ppos)⟩

variable [Fintype σ]

theorem agreement (hM : M.Valid) {i j : ℤ} (h : M.letter S i = M.letter S j) :
    M.x S i ∈ allowed S (matrix M S (j-i)) := by
  let Y := matrix M S (j-i)
  let δ := fun a l => M.Y S j a l - M.Y S i a l - Y a l
  have hδ : δ ∈ errList S.P :=
    Fintype.mem_piFinset.mpr fun a => Fintype.mem_piFinset.mpr fun l =>
      correction M.grid i j (hM.zeta_bound a l) S.ppos
  refine (mem_allowed S).mpr ⟨M.x_range S i,δ,hδ,?_⟩
  intro a
  have hx : M.x S i = M.x S j := congrArg Prod.fst h
  have hz : M.z S j a = M.z S i a :=
    (congrFun (congrArg (fun l : Letter σ => l.2.1) h) a).symm
  rw [Sample.z,Sample.z,← hx] at hz
  have hd : dot (adj Y δ a) (M.x S i) =
      dot (M.Y S j a) (M.x S i) - dot (M.Y S i a) (M.x S i) := by
    rw [dot,dot,dot,← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    simp only [adj,δ]
    ring
  change dot (adj Y δ a) (M.x S i) % (S.Q : ℤ) ∈ nearSet S
  rw [hd]
  exact near_of_bin S hz

#print axioms correction
#print axioms near_of_bin
#print axioms agreement
end MatrixProb
