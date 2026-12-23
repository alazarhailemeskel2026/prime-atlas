import SumsetModerateMiddle
import SumsetModerateCoefficient

/-!
# A test progression with a controlled exponent

The dyadic scale B need only satisfy B(4M)² ≤ d² and Bh² ≤ d².
These conditions let us use the exact square cutoff B ≤ t² for
the selected step t. This suffices for the clean window and long
tests at scale B. Each selected progression is anchored at the sum
of a specified original term and a support point. Truncating the
central progression at k+l bounds the span needed for a finite box.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
namespace SumsetModerate

variable {T U : Finset ℤ} {H : Candidate} {a b : ℤ} {θ : Params} {C : ℝ}
  {d D g u v k l M B : ℕ}

theorem M_pos (hM : 32 ≤ xi θ * M) : 0 < M := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hM
  norm_num at hM

theorem M_lt_length (hk : 10*M^2 + 10 ≤ k) : M < k := by
  rcases Nat.eq_zero_or_pos M with h | h
  · omega
  · have : M ≤ M^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ h
    omega

theorem uv_bound (hu : u < M) (hv : v < 4*M) : 2*(u*v) ≤ 8*M^2 := by
  have h := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hu.le hv.le)
  exact h.trans_eq (by ring)

theorem small_numerator (r : Reduced d D g u v)
    (ht : Run T k a d) (hs : Run U l b D) (hl : 0 < l) (hk : M ≤ k)
    (h : (maskSum T U).card < T.card + M*(l-1)) : u < M := by
  by_contra! hu
  exact h.not_ge ((Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (le_min hk hu)) _).trans (r.growth ht hs hl))

private theorem separated_growth (r : Reduced d D g u v)
    (ht : Run T k a d) (hs : Run U l b D) (hl : 0 < l)
    (hk : 0 < k) (hm : M ≤ k) (hv : l ≤ v) :
    k + M*(l-1) ≤ (maskSum T U).card := by
  have h := (r.residues ht hs hk hl).2
  rw [min_eq_left hv] at h
  have he (x y : ℕ) (hy : 0 < y) : x+x*(y-1) = x*y := by
    calc
      _ = x*(1+(y-1)) := by ring
      _ = _ := by rw [show 1+(y-1) = y by omega]
  calc
    _ ≤ k + k*(l-1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
    _ = l + l*(k-1) := by rw [he k l hl, he l k hk, Nat.mul_comm]
    _ ≤ U.card + l*(k-1) := Nat.add_le_add_right hs.card _
    _ ≤ _ := h

private theorem square_step {t v n : ℕ} (h : B*n^2 ≤ d^2)
    (hv : v ≤ n) (hd : d ≤ v*t) (hn : 0 < n) : B ≤ t^2 := by
  have he : d^2 ≤ t^2*n^2 := by
    rw [← mul_pow, Nat.mul_comm t n]
    exact Nat.pow_le_pow_left (hd.trans (Nat.mul_le_mul_right _ hv)) _
  exact Nat.le_of_mul_le_mul_right (h.trans he) (pow_pos hn 2)

/-- First term information retained for the clean interval and for
subsequent uses of the shifted reference site. -/
def Anchor (T : Finset ℤ) (a : ℤ) (d k : ℕ) (c : ℤ) : Prop :=
  ∃ i < k, ∃ e ∈ T, c = a + (i : ℤ)*d + e

structure Selection (θ : Params) (C : ℝ) (M B : ℕ)
    (T : Finset ℤ) (H : Candidate) (a : ℤ) (d k : ℕ) (c : ℤ) (t m : ℕ) : Prop where
  anchor : Anchor (supp H) a d k c
  run : Run (maskSum T (supp H)) m c t
  positive : 0 < m
  length : m ≤ k + H.size
  lower : B ≤ t^2
  upper : t ≤ M*d
  cost : Coefficient θ M C (height H) k (maskSum T (supp H)).card m

/-- Deterministic choice of a test in the enlarged mask. -/
theorem select_test (hM : 32 ≤ xi θ * M) (hk : 10*M^2 + 10 ≤ k)
    (ht : Run T k a d) (hs : StableRun θ C H b D l)
    (hB : B*(4*M)^2 ≤ d^2) (hH : B*H.size^2 ≤ d^2) :
    ∃ c t m, Selection θ C M B T H a d k c t m := by
  have hmp := M_pos hM
  have hmk := (M_lt_length hk).le
  have hkp : 0 < k := hmp.trans_le hmk
  have hbase := ht.subset (left_subset_sum T (supp_zero H))
  have hsum := growth_support ht hkp H
  have hz := (Nat.add_le_add_right ht.card _).trans hsum
  have hlz := hs.run.card
  have hsize := hlz.trans (supp_size H)
  have hsupp := hs.run.first hs.pos
  have hold : l < 4*M ∨ k + M*(l-1) ≤ (maskSum T (supp H)).card →
      ∃ c t m, Selection θ C M B T H a d k c t m := by
    intro hold
    refine ⟨a, d, k, ⟨0, hkp, 0, supp_zero H, by simp⟩, hbase, hkp, Nat.le_add_right _ _,
      ?_, Nat.le_mul_of_pos_left _ hmp, coefficient_keep hM hs.pos hlz hz hs.bound hold⟩
    exact square_step (v := 1) hB (by omega) (by simp) (by omega)
  by_cases h : l < 4*M ∨ k + M*(l-1) ≤ (maskSum T (supp H)).card
  · exact hold h
  push_neg at h
  obtain ⟨g, u, v, r⟩ := reduced_exists ht.1 hs.run.1
  have hu := small_numerator r ht hs.run hs.pos hmk
    (h.2.trans_le (Nat.add_le_add_right ht.card _))
  rcases lt_or_ge v (4*M) with hv | hv
  · obtain ⟨m, hr, huk, hpos, _, hlen⟩ := r.middle ht hs.run hu hv hk h.1
    let n := min m (k+l)
    have hn : Run (maskSum T (supp H)) n (a + (u : ℤ)*d + b) g :=
      ⟨hr.1, fun i hi => hr.2 i (hi.trans_le (min_le_left _ _))⟩
    have htsq := square_step hB hv.le r.step.le (by omega)
    have hlen' : k+l ≤ n + 1 + 8*M^2 := by
      have := uv_bound hu hv
      unfold n
      omega
    refine ⟨_, _, n, ⟨u, huk, b, hsupp, rfl⟩, hn, ?_, ?_, htsq,
      r.scale_le.trans (Nat.le_mul_of_pos_left _ hmp), coefficient_middle hz hn.card hs.bound hlen'⟩
    · unfold n
      omega
    · exact (min_le_right _ _).trans (Nat.add_le_add_left hsize _)
  · have hvl : v < l :=
      lt_of_not_ge fun hlo => h.2.not_ge (separated_growth r ht hs.run hs.pos hkp hmk hlo)
    have htsq := square_step hH (hvl.le.trans hsize) r.step_le (hs.pos.trans_le hsize)
    have hg := (r.residues ht hs.run hkp hs.pos).2
    have hg' := (Nat.add_le_add_left
      (Nat.mul_le_mul_right (k-1) (show M ≤ min l v by omega)) _).trans hg
    refine ⟨a+b, D, l, ⟨0, hkp, b, hsupp, by simp⟩, sum_run (ht.first hkp) hs.run,
      hs.pos, by omega, htsq, r.other_le.trans (Nat.mul_le_mul_right _ hu.le),
      coefficient_other hM hkp hlz hs.bound hg'⟩

#print axioms small_numerator
#print axioms select_test
end SumsetModerate
