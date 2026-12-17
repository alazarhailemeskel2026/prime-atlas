import AuditFair
set_option autoImplicit false

/-!
# Sharp mixture conditions and rigidity of the receiver

An optimal encoder for the uniform mean has exactly one optimal decoder.
Independent private random coins at the receiver cannot change this decoder
when the overall mean is optimal.
-/
namespace Cube.Audit
open Cube.Simplex Cube.SharedCoins Cube.Optimal
variable {n : Nat}

private theorem forced (a : Writer) (f : Reader)
    (e : sum 14 (mistakes a f) = 56768)
    (x : W 14) (i : W 4) (h : dist x (f i) ≤ 3) : a x = i := by
  obtain ⟨sp,best⟩ := (mean_iff a f).mp e
  by_cases same : a x = i
  · exact same
  · have hi := sp (a x) i same
    have lo := best x i
    have t := (tripleBounds x (f (a x)) (f i)).2.2.1
    omega

private def ball3 (d : Nat) := ind (d ≤ 3)

private theorem meet : ∀ d : Fin 7, 1 ≤ inter ball3 ball3 14 d.val := by
  decide +kernel

private theorem separate (a : Writer) (f g : Reader)
    (ef : sum 14 (mistakes a f) = 56768)
    (eg : sum 14 (mistakes a g) = 56768)
    (i j : W 4) (ne : i ≠ j) : 7 ≤ dist (f i) (g j) := by
  have zero (x : W 14) : ball3 (dist x (f i)) * ball3 (dist x (g j)) = 0 := by
    by_cases h : dist x (f i) ≤ 3
    · have nn : ¬ dist x (g j) ≤ 3 := fun v =>
        ne ((forced a f ef x i h).symm.trans (forced a g eg x j v))
      simp [ball3,ind,nn]
    · simp [ball3,ind,h]
  have h := sum_congr zero
  rw [sum_inter,sum_const,Int.mul_zero] at h
  by_cases b : dist (f i) (g j) < 7
  · have u : 1 ≤ inter ball3 ball3 14 (dist (f i) (g j)) := meet ⟨_,b⟩
    omega
  · omega

theorem unique_receiver (a : Writer) (f g : Reader)
    (ef : sum 14 (mistakes a f) = 56768)
    (eg : sum 14 (mistakes a g) = 56768) : f = g := by
  have eq : Equidistant (parityCode g) :=
    (equality14 g).mp ((characterize14 g).mpr ((mean_iff a g).mp eg).1)
  funext i
  let D (j : W 4) := (dist (parityCode f i) (parityCode g j) : Int)
  have low (j : W 4) : 8 - 8*ind (j=i) ≤ D j := by
    by_cases h : j=i
    · simp [D,ind,h]
    · have near := separate a f g ef eg i j (Ne.symm h)
      have even := dist_parity (parityCode f i) (parityCode g j)
      have := parityCode_even g j
      have := parityCode_even f i
      have b : dist (f i) (g j) ≤ dist (parityCode f i) (parityCode g j) := by
        rw [parityCode,parityCode,appendParity,appendParity,dist]; omega
      simp only [ind,if_neg h,D]
      omega
  have tight : sum 4 (fun j => 8 - 8*ind (j=i)) = sum 4 D := by
    have t := distances_first _ eq (parityCode f i)
    change sum 4 (fun j => D j - 7) = 8 at t
    rw [sum_sub,sum_const] at t
    rw [sum_sub,sum_const,mul_sum,sum_delta]
    omega
  have hi := (sum_tight low).mp tight i
  have z : dist (parityCode f i) (parityCode g i) = 0 := by
    simp [D,ind] at hi
    omega
  exact (W.cons.inj ((dist_zero _ _).mp z)).2

-- General saturation principle. Averages over inputs and seeds meet
-- back-to-back, so each input expectation and each active seed is tight.
private theorem saturate (w : W n → Int) (cost : W n → W 14 → Int)
    (hw : ∀ s, 0 ≤ w s) (floor : ∀ s, 56768 ≤ sum 14 (cost s))
    (bound : ∀ x, 256 * sum n (fun s => w s * cost s x) ≤ 887 * sum n w) :
    (∀ x, 256 * sum n (fun s => w s * cost s x) = 887 * sum n w) ∧
    (∀ s, 0 < w s → sum 14 (cost s) = 56768) := by
  have lo (s : W n) : w s * 56768 ≤ w s * sum 14 (cost s) :=
    Int.mul_le_mul_of_nonneg_left (floor s) (hw s)
  have lower := sum_le lo
  have upper := sum_le bound
  have ex : sum 14 (fun x => 256 * sum n (fun s => w s * cost s x)) =
      256 * sum n (fun s => w s * sum 14 (cost s)) := by
    rw [mul_sum,sum_comm]; simp only [mul_sum]
  rw [sum_mul] at lower
  rw [ex,sum_const] at upper
  constructor
  · apply (sum_tight bound).mp
    rw [ex,sum_const]
    omega
  · intro s pos
    have tight : sum n (fun s => w s * 56768) = sum n (fun s => w s * sum 14 (cost s)) := by
      rw [sum_mul]
      omega
    have e := (sum_tight lo).mp tight s
    exact (Int.eq_of_mul_eq_mul_left (by omega : w s ≠ 0) e).symm

theorem mean_saturation (w : W n → Int) (a : W n → Writer) (b : W n → Reader)
    (hw : ∀ s, 0 ≤ w s)
    (bound : ∀ x, 256 * weightedError w a b x ≤ 887 * sum n w) :
    (∀ x, 256 * weightedError w a b x = 887 * sum n w) ∧
    (∀ s, 0 < w s → sum 14 (mistakes (a s) (b s)) = 56768) :=
  saturate w (fun s => mistakes (a s) (b s)) hw (fun s => error_floor (a s) (b s)) bound

theorem private_invariance {I J : Type} (a : I → Writer) (b : J → Reader)
    (active : ∀ i j, sum 14 (mistakes (a i) (b j)) = 56768) (i₀ : I) (j₀ : J) :
    (∀ j, b j = b j₀) ∧
    (∀ i j x, mistakes (a i) (b j) x = mistakes (a i₀) (b j₀) x) ∧
    (∀ i j x, failure (a i) (b j) x = failure (a i₀) (b j₀) x) := by
  have unique := fun j => unique_receiver (a i₀) (b j) (b j₀) (active i₀ j) (active i₀ j₀)
  have same (i : I) (j : J) (x : W 14) :
      dist x (b j (a i x)) = dist x (b j₀ (a i₀ x)) := by
    rw [unique j]
    exact Nat.le_antisymm (((mean_iff _ _).mp (active i j₀)).2 x (a i₀ x))
      (((mean_iff _ _).mp (active i₀ j₀)).2 x (a i x))
  exact ⟨unique,fun i j x => congrArg Int.ofNat (same i j x),
    fun i j x => by rw [SharedCoins.failure,SharedCoins.failure,same]⟩

#print axioms unique_receiver
#print axioms private_invariance
#print axioms mean_saturation
end Cube.Audit
