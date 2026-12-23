import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# A finite supply of copies of each weight

In the bounded-comparability and short-factor arguments, a common
arithmetic step reserves R copies of each positive weight. The set
sums V R consists of the totals that can be realized from this supply.

For gcd one and largest weight b, we count at least
(R+1)·min(b,R+1) distinct totals. When R ≥ b-1 the totals include
the interval [(b-1)²,R·b]. This includes the required interval
[b²,R·b] for R ≥ b. The shift argument also works when b = 1.
Scaling gives the progression in the original units for any nonempty
finite set of positive weights.
-/

set_option autoImplicit false
namespace WeightedReservoir
open Finset
noncomputable section

/-- Every weight v in V can be used from zero up to R times. -/
def sums (V : Finset ℕ) (R : ℕ) : Finset ℕ := by
  classical
  exact (range (R * (∑ v ∈ V, v) + 1)).filter fun n =>
    ∃ f : ℕ → ℕ, (∀ v ∈ V, f v ≤ R) ∧ (∑ v ∈ V, f v * v) = n

variable {V : Finset ℕ} {b j n R : ℕ}

theorem mem_sums : n ∈ sums V R ↔
    ∃ f : ℕ → ℕ, (∀ v ∈ V, f v ≤ R) ∧ (∑ v ∈ V, f v * v) = n := by
  classical
  unfold sums
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨f,hf,rfl⟩
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), f,hf,rfl⟩
    rw [mul_sum]
    exact sum_le_sum (fun v hv => Nat.mul_le_mul_right v (hf v hv))

theorem zero_mem (V : Finset ℕ) (R : ℕ) : 0 ∈ sums V R :=
  mem_sums.mpr ⟨fun _ => 0, fun _ _ => Nat.zero_le _, by simp⟩

theorem sums_mono (hj : j ≤ R) : sums V j ⊆ sums V R := by
  intro x hx
  obtain ⟨f,hf,hs⟩ := mem_sums.mp hx
  exact mem_sums.mpr ⟨f, fun v hv => (hf v hv).trans hj, hs⟩

/-- Add one more copy of the specified weight. -/
theorem add_mem_sums {v : ℕ} (hv : v ∈ V) (hn : n ∈ sums V j) :
    n + v ∈ sums V (j+1) := by
  obtain ⟨f,hf,rfl⟩ := mem_sums.mp hn
  refine mem_sums.mpr ⟨fun i => f i + if i = v then 1 else 0, ?_, ?_⟩
  · intro i hi
    exact Nat.add_le_add (hf i hi) (by split <;> omega)
  · simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    simp [hv]

/-- Allocate the copies of b separately from the smaller weights. -/
theorem add_max_mem {k : ℕ} (hb : b ∈ V) (hn : n ∈ sums (V.erase b) R)
    (hk : k ≤ R) : n + k*b ∈ sums V R := by
  obtain ⟨f,hf,rfl⟩ := mem_sums.mp hn
  let g := fun i => if i = b then k else f i
  refine mem_sums.mpr ⟨g, ?_, ?_⟩
  · intro i hi
    by_cases he : i = b
    · simpa only [g, if_pos he] using hk
    · simpa only [g, if_neg he] using hf i (mem_erase.mpr ⟨he, hi⟩)
  · rw [← sum_erase_add _ (fun i => g i*i) hb]
    exact congrArg₂ Nat.add
      (sum_congr rfl fun i hi => by simp [g, (mem_erase.mp hi).1])
      (by simp [g])

/-! ## A finite set stable under translation by the generators -/

/-- Shifting by v preserves the represented residues modulo b. -/
private def stable (S : Finset ℕ) (b v : ℕ) : Prop :=
  ∀ x : ℕ, x % b ∈ S → (x + v) % b ∈ S

private theorem stable_add {S : Finset ℕ} {u v : ℕ}
    (hu : stable S b u) (hv : stable S b v) : stable S b (u + v) := by
  intro x hx
  rw [← Nat.add_assoc]
  exact hv _ (hu x hx)

private theorem stable_mul {S : Finset ℕ} {u : ℕ}
    (hu : stable S b u) (k : ℕ) : stable S b (k * u) := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    rw [Nat.succ_mul]
    exact stable_add ih hu

/-- Reduction modulo another stable shift is possible with positive
sums alone. We add b-1 further copies of the multiple being removed. -/
private theorem stable_mod {S : Finset ℕ} {u v : ℕ} (hb : 0 < b)
    (hu : stable S b u) (hv : stable S b v) : stable S b (u % v) := by
  have h := stable_add hu (stable_mul (stable_mul hv (u/v)) (b-1))
  have he : u + (b-1) * (u/v * v) = u % v + b * (u/v * v) := by
    have hd : u % v + u/v*v = u := Nat.mod_add_div' _ _
    calc
      _ = u % v + u/v*v + (b-1) * (u/v * v) :=
        congrArg (fun x => x + (b-1) * (u/v * v)) hd.symm
      _ = u % v + ((b-1)+1) * (u/v * v) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hb]
  rw [he] at h
  intro x hx
  simpa only [← Nat.add_assoc, Nat.add_mul_mod_self_left] using h x hx

private theorem all_residues (S : Finset ℕ) (hb : 0 < b)
    (h0 : 0 ∈ S) (hg : V.gcd id = 1) (hs : ∀ v ∈ V, stable S b v) :
    range b ⊆ S := by
  classical
  let D := (range (b+1)).filter (fun v => 0 < v ∧ stable S b v)
  have hD : D.Nonempty := by
    refine ⟨b, mem_filter.mpr ⟨mem_range.mpr (by omega), hb, ?_⟩⟩
    intro x hx
    simpa using hx
  let d := D.min' hD
  obtain ⟨hdb,hd,hds⟩ := mem_filter.mp (show d ∈ D from min'_mem _ hD)
  have hd' : d ≤ b := Nat.le_of_lt_succ (mem_range.mp hdb)
  have hdv : d ∣ V.gcd id := by
    apply Finset.dvd_gcd
    intro v hv
    change d ∣ v
    apply Nat.dvd_of_mod_eq_zero
    by_contra hne
    have hvd : v % d < d := Nat.mod_lt _ hd
    have hm : v % d ∈ D := mem_filter.mpr
      ⟨mem_range.mpr (by omega), Nat.pos_of_ne_zero hne, stable_mod hb (hs v hv) hds⟩
    exact Nat.not_le.mpr hvd (D.min'_le _ hm)
  rw [hg] at hdv
  have h1 : d = 1 := Nat.eq_one_of_dvd_one hdv
  intro r hr
  have hr' : r < b := mem_range.mp hr
  have h := stable_mul hds r 0 (by simpa using h0)
  simpa [h1, Nat.mod_eq_of_lt hr'] using h

/-! ## Growth of the represented residue classes -/

/-- These residues have witnesses using only weights other than b.
The coefficient and total bounds make the final interval estimate explicit. -/
def residues (V : Finset ℕ) (b j : ℕ) : Finset ℕ :=
  ((sums (V.erase b) j).filter fun n => n ≤ j*(b-1)).image (fun n => n % b)

theorem mem_residues {r : ℕ} : r ∈ residues V b j ↔
    ∃ n ∈ sums (V.erase b) j, n ≤ j*(b-1) ∧ n % b = r := by
  simp only [residues, mem_image, mem_filter]
  constructor
  · rintro ⟨n, ⟨hn, hle⟩, hmod⟩
    exact ⟨n, hn, hle, hmod⟩
  · rintro ⟨n, hn, hle, hmod⟩
    exact ⟨n, ⟨hn, hle⟩, hmod⟩

private theorem zero_residue (V : Finset ℕ) (b j : ℕ) :
    0 ∈ residues V b j :=
  mem_residues.mpr ⟨0,zero_mem _ _, Nat.zero_le _, Nat.zero_mod _⟩

private theorem residues_lt (V : Finset ℕ) (hb : 0 < b) (j : ℕ) :
    residues V b j ⊆ range b := by
  intro r hr
  obtain ⟨n,_,_,rfl⟩ := mem_residues.mp hr
  exact mem_range.mpr (Nat.mod_lt n hb)

private theorem residues_step (V : Finset ℕ) (b j : ℕ) :
    residues V b j ⊆ residues V b (j+1) := by
  intro r hr
  obtain ⟨n,hn,hbound,rfl⟩ := mem_residues.mp hr
  exact mem_residues.mpr
    ⟨n, sums_mono (Nat.le_succ j) hn,
      hbound.trans (Nat.mul_le_mul_right _ (Nat.le_succ j)), rfl⟩

private theorem residues_stationary (hb : 0 < b) (hmax : ∀ v ∈ V, v ≤ b)
    (hg : V.gcd id = 1) (he : residues V b j = residues V b (j+1)) :
    range b ⊆ residues V b j := by
  refine all_residues _ hb (zero_residue _ _ _) hg ?_
  intro v hv x hx
  by_cases h : v = b
  · subst v
    simpa using hx
  obtain ⟨n,hn,hbound,hmod⟩ := mem_residues.mp hx
  rw [he]
  refine mem_residues.mpr ⟨n+v, add_mem_sums (mem_erase.mpr ⟨h,hv⟩) hn, ?_, ?_⟩
  · rw [Nat.succ_mul]
    exact Nat.add_le_add hbound (Nat.le_sub_one_of_lt (lt_of_le_of_ne (hmax v hv) h))
  · rw [← Nat.mod_add_mod n b v, hmod, Nat.mod_add_mod]

/-- There is at least one additional residue at each step until all
b residues have been reached. -/
theorem residue_count (R : ℕ) (hb : 0 < b) (hmax : ∀ v ∈ V, v ≤ b)
    (hg : V.gcd id = 1) : min b (R+1) ≤ (residues V b R).card := by
  induction R with
  | zero =>
    exact (min_le_right _ _).trans (card_pos.mpr ⟨0, zero_residue V b 0⟩)
  | succ R ih =>
    by_cases hc : (residues V b (R+1)).card ≤ (residues V b R).card
    · have he := eq_of_subset_of_card_le (residues_step V b R) hc
      have hfull := card_le_card (residues_stationary hb hmax hg he)
      rw [card_range, he] at hfull
      exact (min_le_left _ _).trans hfull
    · omega

/-- Choose a representative in each attained residue, then add any
number from zero to R of the b-weight. Distinct choices have distinct totals. -/
theorem card_lower (R : ℕ) (hb : 0 < b) (hmem : b ∈ V)
    (hmax : ∀ v ∈ V, v ≤ b) (hg : V.gcd id = 1) :
    (R+1) * min b (R+1) ≤ (sums V R).card := by
  classical
  let A := residues V b R
  have hex : ∀ r ∈ A, ∃ n : ℕ, n ∈ sums (V.erase b) R ∧ n % b = r := by
    intro r hr
    obtain ⟨n,hn,_,hmod⟩ := mem_residues.mp hr
    exact ⟨n,hn,hmod⟩
  choose! f hf using hex
  calc
    _ ≤ (R+1) * A.card := Nat.mul_le_mul_left _ (residue_count R hb hmax hg)
    _ = ((range (R+1)) ×ˢ A).card := by rw [card_product, card_range]
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => f p.2 + p.1*b)
      · intro p hp
        obtain ⟨hk,hr⟩ := mem_product.mp hp
        exact add_max_mem hmem (hf p.2 hr).1 (Nat.le_of_lt_succ (mem_range.mp hk))
      · intro p hp q hq he
        have hm := congrArg (· % b) he
        change (f p.2 + p.1 * b) % b = (f q.2 + q.1 * b) % b at hm
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            (hf p.2 (mem_product.mp hp).2).2, (hf q.2 (mem_product.mp hq).2).2] at hm
        refine Prod.ext ?_ hm
        change f p.2 + p.1 * b = f q.2 + q.1 * b at he
        rw [hm] at he
        exact Nat.mul_right_cancel hb (Nat.add_left_cancel he)

/-- A representative from the first b-1 stages costs at most (b-1)².
The remaining amount is supplied by copies of b. -/
theorem interval_sharp (hb : 0 < b) (hmem : b ∈ V)
    (hmax : ∀ v ∈ V, v ≤ b) (hg : V.gcd id = 1) (hr : b-1 ≤ R)
    (hlo : (b-1)^2 ≤ n) (hhi : n ≤ R*b) :
    n ∈ sums V R := by
  have hcard := residue_count (b-1) hb hmax hg
  rw [Nat.sub_add_cancel hb, min_self] at hcard
  have hall : residues V b (b-1) = range b :=
    eq_of_subset_of_card_le (residues_lt V hb _)
      (by simpa only [card_range] using hcard)
  have hrn : n % b ∈ residues V b (b-1) := by
    rw [hall]
    exact mem_range.mpr (Nat.mod_lt _ hb)
  obtain ⟨m,hm,hsmall,hmod⟩ := mem_residues.mp hrn
  have hmn : m ≤ n := hsmall.trans (by simpa only [pow_two] using hlo)
  let k := n/b - m/b
  have hk : k ≤ R := by
    have h := Nat.div_le_div_right hhi (c:=b)
    rw [Nat.mul_div_cancel _ hb] at h
    exact (Nat.sub_le _ _).trans h
  have he : m + k*b = n := by
    have hdiv := Nat.div_le_div_right hmn (c:=b)
    have h1 := Nat.mod_add_div' n b
    have h2 := Nat.mod_add_div' m b
    unfold k
    rw [Nat.sub_mul]
    omega
  rw [← he]
  exact add_max_mem hmem (sums_mono hr hm) hk

theorem interval (hb : 0 < b) (hmem : b ∈ V)
    (hmax : ∀ v ∈ V, v ≤ b) (hg : V.gcd id = 1) (hr : b ≤ R) :
    Icc (b^2) (R*b) ⊆ sums V R := by
  intro n hn
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
  exact interval_sharp hb hmem hmax hg ((Nat.sub_le _ _).trans hr)
    ((Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans hlo) hhi

/-! ## Scaling back to the original weights -/

/-- Divide the weights by their gcd. -/
def units (W : Finset ℕ) : Finset ℕ := W.image (fun w => w / W.gcd id)

theorem units_gcd {W : Finset ℕ} {w : ℕ} (hw : w ∈ W) (hw' : 0 < w) :
    (units W).gcd id = 1 := by
  unfold units
  rw [gcd_image]
  exact gcd_div_id_eq_one hw hw'.ne'

theorem units_scale (W : Finset ℕ) :
    (units W).image (fun v => W.gcd id * v) = W := by
  ext w
  rw [units, image_image]
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    change W.gcd id * (v / W.gcd id) ∈ W
    rwa [Nat.mul_div_cancel' (show W.gcd id ∣ v from gcd_dvd hv)]
  · intro h
    exact mem_image.mpr ⟨w,h,Nat.mul_div_cancel' (show W.gcd id ∣ w from gcd_dvd h)⟩

/-- Multiplication by g carries the normalized totals to the totals
for the corresponding original weights. -/
theorem sums_scale (V : Finset ℕ) (R : ℕ) {g : ℕ} (hg : 0 < g) :
    sums (V.image (fun v => g * v)) R =
      (sums V R).image (fun n => g * n) := by
  have hinj : Set.InjOn (fun v => g * v) (V : Set ℕ) :=
    fun _ _ _ _ he => Nat.mul_left_cancel hg he
  ext n
  constructor
  · intro hn
    obtain ⟨f,hf,rfl⟩ := mem_sums.mp hn
    refine mem_image.mpr ⟨∑ v ∈ V, f (g*v)*v, mem_sums.mpr
      ⟨fun v => f (g*v), fun v hv => hf _ (mem_image_of_mem _ hv), rfl⟩, ?_⟩
    rw [sum_image hinj, mul_sum]
    exact sum_congr rfl fun v _ => by ring
  · intro hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨f,hf,rfl⟩ := mem_sums.mp hk
    refine mem_sums.mpr ⟨fun w => f (w/g), ?_, ?_⟩
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      simp only [Nat.mul_div_cancel_left _ hg]
      exact hf _ hv
    · rw [sum_image hinj, mul_sum]
      apply sum_congr rfl
      intro v _
      simp only [Nat.mul_div_cancel_left _ hg]
      ring

/-- Joint count and progression statements with g the actual gcd and
b the largest weight in the normalized units. -/
theorem reservoir (W : Finset ℕ) (R : ℕ) (hW : W.Nonempty)
    (hpos : ∀ w ∈ W, 0 < w) :
    let g := W.gcd id
    let b := W.max' hW / g
    0 < g ∧ 0 < b ∧ W.max' hW = g*b ∧
      (R+1) * min b (R+1) ≤ (sums W R).card ∧
      (b-1 ≤ R → (Icc ((b-1)^2) (R*b)).image (fun n => g*n) ⊆ sums W R) := by
  let g := W.gcd id
  let b := W.max' hW / g
  have hw : W.max' hW ∈ W := W.max'_mem hW
  have hp := hpos _ hw
  have he : g*b = W.max' hW :=
    Nat.mul_div_cancel' (show W.gcd id ∣ W.max' hW from gcd_dvd hw)
  have hg : 0 < g := by
    by_contra h
    have hz : g = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h)
    rw [hz,zero_mul] at he
    omega
  have hb : 0 < b := by
    by_contra h
    have hz : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h)
    rw [hz,mul_zero] at he
    omega
  have hmem : b ∈ units W := mem_image_of_mem _ hw
  have hmax : ∀ v ∈ units W, v ≤ b := by
    intro v hv
    obtain ⟨w,hmemw,rfl⟩ := mem_image.mp hv
    exact Nat.div_le_div_right (W.le_max' _ hmemw)
  have hone := units_gcd hw hp
  have hs : sums W R = (sums (units W) R).image (fun n => g*n) := by
    rw [← sums_scale _ _ hg, units_scale]
  refine ⟨hg,hb,he.symm,?_,?_⟩
  · rw [hs, card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hg h)]
    exact card_lower R hb hmem hmax hone
  · intro hR x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    rw [hs]
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_image_of_mem _ (interval_sharp hb hmem hmax hone hR hl hu)

#print axioms card_lower
#print axioms interval
#print axioms interval_sharp
#print axioms reservoir
end
end WeightedReservoir
