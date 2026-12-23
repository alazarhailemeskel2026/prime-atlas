import SumsetModerateChoice

/-!
# A long run when the denominator is large

Suppose the growth is less than M(l-1) and v ≥ 4M. If no
generator among the specified k terms starts a run of length k+l,
record its endpoint together with the quotient by v of the number
of extra terms beyond its first l terms. Equal endpoints force
congruent last indices modulo v. Thus these records determine
the generator, but there are fewer than k records available.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
namespace SumsetModerate

variable {T U W : Finset ℤ} {k l d D g u v M : ℕ} {a b : ℤ}

private theorem div_recover {i j n : ℕ} (hi : n ≤ i) (hj : n ≤ j)
    (h : i ≡ j [MOD v]) (hd : (i-n)/v = (j-n)/v) : i = j := by
  have hm : (i-n)%v = (j-n)%v := h.sub_right hi hj
  have hi' := Nat.mod_add_div (i-n) v
  rw [hm, hd, Nat.mod_add_div] at hi'
  omega

private theorem records_bound (hM : 0 < M) (hk : 10*M^2 + 10 ≤ k) (hv : 4*M ≤ v) :
    M * (k/v+1) < k := by
  have hs : M ≤ M^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hM
  have hv' := (Nat.mul_le_mul_right (k/v) hv).trans (Nat.mul_div_le k v)
  rw [Nat.mul_assoc] at hv'
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The long progression has the same second summand b at its start. -/
theorem long_from_few_ends (r : Reduced d D g u v) (R : Runs T W b D l)
    (ht : Run T k a d) (hM : 0 < M) (hk : 10*M^2 + 10 ≤ k) (hv : 4*M ≤ v)
    (he : R.ends.card ≤ M) :
    ∃ i < k, Run W (k+l) (a + (i : ℤ)*d + b) D := by
  let x (i : ℕ) := a + (i : ℤ)*d
  by_cases h : ∃ i < k, k+l ≤ R.last (x i)+1
  · obtain ⟨i, hi, hlen⟩ := h
    have hrun := R.cover _ (ht.2 i hi)
    exact ⟨i, hi, hrun.1, fun j hj => hrun.2 j (hj.trans_le hlen)⟩
  push_neg at h
  let f (i : ℕ) := (R.endpoint (x i), (R.last (x i)-(l-1))/v)
  have maps : ∀ i < k, f i ∈ R.ends ×ˢ range (k/v+1) := by
    intro i hi
    refine mem_product.mpr ⟨R.endpoint_mem (ht.2 i hi), mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by have := h i hi; omega :
      R.last (x i)-(l-1) ≤ k))
  have inj : ∀ i < k, ∀ j < k, f i = f j → i = j := by
    intro i hi j hj heq
    have he₁ : R.endpoint (x i) = R.endpoint (x j) := congrArg Prod.fst heq
    have he₂ : (R.last (x i)-(l-1))/v = (R.last (x j)-(l-1))/v := congrArg Prod.snd heq
    have hmi : l ≤ R.last (x i)+1 := R.lower _ (ht.2 i hi)
    have hmj : l ≤ R.last (x j)+1 := R.lower _ (ht.2 j hj)
    have hm := (r.collision he₁).2
    have he₃ : R.last (x i) = R.last (x j) := div_recover (by omega) (by omega) hm he₂
    unfold Runs.endpoint at he₁
    rw [he₃] at he₁
    have hxx : x i = x j := add_right_cancel (add_right_cancel he₁)
    have hd : (d : ℤ) ≠ 0 := by exact_mod_cast ht.1.ne'
    exact_mod_cast mul_right_cancel₀ hd (add_left_cancel hxx)
  have hcount := le_card_of_inj_on_range f maps inj
  rw [card_product, card_range] at hcount
  exact False.elim ((records_bound hM hk hv).not_ge
    (hcount.trans (Nat.mul_le_mul_right _ he)))

/-- For the second case of the giant-weight lemma, the selected
progression is no shorter than the original, its step is at most d,
and the loss relative to k+l is bounded explicitly. -/
theorem anchored_long (r : Reduced d D g u v)
    (ht : Run T k a d) (hs : Run U l b D) (hz : 0 ∈ U)
    (hM : 0 < M) (hk : 10*M^2 + 10 ≤ k) (hl : 4*M ≤ l)
    (hsmall : (maskSum T U).card < T.card + M*(l-1)) :
    D ≤ M*d ∧ ∃ c t m, Anchor U a d k c ∧ Run (maskSum T U) m c t ∧
      k ≤ m ∧ t ≤ d ∧ k+l ≤ m + 1 + 8*M^2 := by
  have hl' : 0 < l := by omega
  have hu := small_numerator r ht hs hl' (M_lt_length hk).le hsmall
  refine ⟨r.other_le.trans (Nat.mul_le_mul_right _ hu.le), ?_⟩
  rcases lt_or_ge v (4*M) with hv | hv
  · obtain ⟨m, hr, huk, _, _, hlen⟩ := r.middle ht hs hu hv hk hl
    have := uv_bound hu hv
    rcases le_total k m with hkm | hmk
    · exact ⟨_, _, _, ⟨u, huk, b, hs.first hl', rfl⟩, hr, hkm, r.scale_le, by omega⟩
    · exact ⟨a, d, k, ⟨0, by omega, 0, hz, by simp⟩, ht.subset (left_subset_sum T hz),
        le_rfl, le_rfl, by omega⟩
  · obtain ⟨R⟩ := runs_exist hl' hs T
    have he : R.ends.card ≤ M := by
      by_contra! h
      have hh := (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.le) _).trans R.growth
      exact hsmall.not_ge hh
    obtain ⟨i, hi, hr⟩ := long_from_few_ends r R ht hM hk hv he
    have hstep : D ≤ d := by
      rw [r.step, r.other]
      exact Nat.mul_le_mul_right _ (by omega)
    exact ⟨_, _, _, ⟨i, hi, b, hs.first hl', rfl⟩, hr, Nat.le_add_right _ _, hstep, by omega⟩

#print axioms long_from_few_ends
#print axioms anchored_long
end SumsetModerate
