import ForcedWordRemaining

/-!
# The ordinary short-window reduction including the remote-origin estimate
-/

set_option autoImplicit false
noncomputable section

section

/-!
## Remote origins for all retained indices

A nonordinary word in a full window requires its origin interval
to cross a multiple of 2^floor(m^1.001). Charge the whole interval
of length k d to that possible crossing. Counting by the quotient
and the distance to the next multiple bounds the number of such
origins in any [0,N). This verifies the upper limiting density
directly and uniformly, with no frequency or label assumptions.
-/

open Finset PilotTransfer Filter
open LocalDeletion.Marker.Scale (dominate)
open scoped Classical

namespace ForcedWord
namespace Remote

variable {m x i d k N w P : ℕ}

def index (m : ℕ) := ⌊(m:ℝ) ^ (1001/1000:ℝ)⌋₊
def period (m : ℕ) := 2 ^ index m
def starts (P w N : ℕ) := (range N).filter fun x => x/P ≠ (x+w)/P

theorem period_pos (m : ℕ) : 0 < period m := by unfold period; positivity

theorem ordinary (c : Config) (hx : x ∈ range N)
    (h : x ∉ starts (period m) (windowSpan d k) N) (hi : i < d) :
    c.ordinary m (x+i) d k := by
  have he : x / period m = (x + k*d) / period m := by
    by_contra hn
    exact h (mem_filter.mpr ⟨hx, hn⟩)
  intro j hj l _ hl
  have h₀ := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) (1001/1000:ℝ))
  have hi' : (index m : ℝ) < (l:ℝ) + 1 := h₀.trans_lt hl
  have hi'' : index m < l+1 := by exact_mod_cast hi'
  refine cell_eq (U := index m) ?_ (by omega)
  have hpos : i + j*d < k*d := by
    calc
      _ < d+j*d := Nat.add_lt_add_right hi _
      _ = (j+1)*d := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right d hj
  exact le_antisymm
    ((Nat.div_le_div_right (show x+i+j*d ≤ x+k*d by omega)).trans
      (he.symm.le.trans (Nat.div_le_div_right (Nat.le_add_right _ _))))
    (Nat.div_le_div_right (Nat.le_add_right _ _))

theorem count (hp : 0 < P) (w N : ℕ) : (starts P w N).card ≤ (N/P + 1)*w := by
  let f := fun j => (j/P, P-1-j%P)
  have hm : ∀ j ∈ starts P w N, f j ∈ range (N/P + 1) ×ˢ range w := by
    intro j hj
    obtain ⟨hj, hne⟩ := mem_filter.mp hj
    have hlt : j/P < (j+w)/P :=
      lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_add_right _ _)) hne
    have hsum := (Nat.le_div_iff_mul_le hp).mp (show j/P+1 ≤ (j+w)/P from hlt)
    rw [Nat.succ_mul, Nat.mul_comm (j/P)] at hsum
    have he := Nat.mod_add_div j P
    have hmod := Nat.mod_lt j hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hj).le)), mem_range.mpr
        (show P-1-j%P < w by omega)⟩
  have hi : Function.Injective f := by
    intro a b hab
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hab
    have ha := Nat.mod_lt a hp
    have hb := Nat.mod_lt b hp
    have he := Nat.mod_add_div a P
    rw [h₁] at he
    have ht := Nat.mod_add_div b P
    omega
  simpa only [card_product, card_range] using card_le_card_of_injOn f hm hi.injOn

theorem density (hp : 0 < P) (w : ℕ) :
    UpperLimit (fun N => ((starts P w N).card:ℝ) / N) ((w:ℝ) / P) := by
  intro e he
  obtain ⟨M,hM⟩ := exists_nat_gt ((w:ℝ) / e)
  refine ⟨M, ?_⟩
  intro N hN
  have hw := hM.trans_le (Nat.cast_le.mpr hN)
  have hn : 0 < (N:ℝ) := (div_nonneg (Nat.cast_nonneg w) he.le).trans_lt hw
  have hp' := (Nat.cast_pos (α := ℝ)).mpr hp
  have hdiv : (↑(N/P):ℝ) * P ≤ N := by exact_mod_cast Nat.div_mul_le_self N P
  have hu : (↑(N/P):ℝ) * w ≤ (w:ℝ)/P * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp', mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg w)).trans_eq (mul_comm _ _)
  rw [div_le_iff₀ hn]
  have hh : ((starts P w N).card:ℝ) ≤ ((↑(N/P):ℝ)+1) * w := by exact_mod_cast count hp w N
  linarith [(div_lt_iff₀ he).mp hw]

theorem cutoff (a : ℕ) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (a+2)*m ≤ index m := by
  have he := dominate (by norm_num : (1:ℝ) < 1001/1000) (a+2) zero_lt_one
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually he)
  refine ⟨M, ?_⟩
  intro m hm
  apply Nat.le_floor
  have ht := hM m hm
  rw [Real.rpow_one, one_mul] at ht
  exact_mod_cast ht

def extra (a : ℕ) : ℝ := (2:ℝ) ^ ((a+2)*(cutoff a).choose)

theorem numerator (hd : AtScale m d) (hk : k ≤ m) (a : ℕ) :
    (d:ℝ)^a * (windowSpan d k:ℝ) ≤ (2:ℝ)^((a+2)*m) := by
  have h : d^a * windowSpan d k ≤ 2^((a+2)*m) := by
    calc
      _ ≤ (2^m)^a * (2^m * 2^m) := Nat.mul_le_mul (Nat.pow_le_pow_left hd.2 _)
        (Nat.mul_le_mul (hk.trans Nat.lt_two_pow_self.le) hd.2)
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  exact_mod_cast h

theorem charge (hd : AtScale m d) (hk : k ≤ m) (a : ℕ) :
    (d:ℝ)^a * ((windowSpan d k:ℝ) / period m) ≤ extra a := by
  have hn := numerator hd hk a
  have hp : (1:ℝ) ≤ period m := by exact_mod_cast period_pos m
  rw [← mul_div_assoc]
  by_cases hm : (cutoff a).choose ≤ m
  · have hbound : (2:ℝ)^((a+2)*m) ≤ (period m:ℝ) := by
      unfold period
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ((cutoff a).choose_spec m hm)
    exact (div_le_one_of_le₀ (hn.trans hbound) (Nat.cast_nonneg _)).trans
      (one_le_pow₀ (by norm_num))
  · refine (div_le_self (by positivity) hp).trans (hn.trans ?_)
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (le_of_not_ge hm))

theorem moment_charge (hd : AtScale m d) (a : ℕ) :
    (d:ℝ)^a * ((2:ℝ) ^ (m^2))⁻¹ ≤ 2^(a^2) := by
  have hd' : (d:ℝ) ≤ 2^m := by exact_mod_cast hd.2
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) hd' a
  rw [← pow_mul] at he
  rw [← div_eq_mul_inv]
  by_cases ha : a ≤ m
  · have ht : m * a ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ ha
    exact (div_le_one_of_le₀ (he.trans (pow_le_pow_right₀ (by norm_num) ht))
      (by positivity)).trans (one_le_pow₀ (by norm_num))
  · have ht : m * a ≤ a^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (le_of_not_ge ha)
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (he.trans (pow_le_pow_right₀ (by norm_num) ht))

def supplement (a : ℕ) : ℝ := 2^(a^2) + extra a

theorem supplement_nonneg (a : ℕ) : 0 ≤ supplement a := by
  unfold supplement extra
  positivity

#print axioms ordinary
#print axioms count
#print axioms density
#print axioms charge
#print axioms moment_charge

end Remote
end ForcedWord

end

section

/-!
## Short-window reduction using only ordinary words

A local moment estimate is needed only for ordinary windows in the
remaining length range. The remote-start count and the small moment
term can both use fixed extra room in the window constants, uniformly
in the size of the interval. The stage exception uses the same decay
estimate that controls long words.
-/

open Finset PilotTransfer WindowMoment
open scoped Classical

namespace ForcedWord

variable {θ : Params} {c : Config} {β ε A : ℝ} {X : ℕ → Pilot}

def WindowBudget (θ : Params) : Prop :=
  ∀ a, θ.longConst a + Remote.supplement a ≤ θ.windowConst a

/-- The finite moment proof may depend on the full interval, the
target sign, and the individual origin. -/
def OrdinaryWindows (c : Config) (β : ℝ) (θ : Params) (X : ℕ → Pilot) : Prop :=
  ∀ (b : Bool) (m d k : ℕ), c.start ≤ m → AtScale m d → 3 ≤ k → k < 2*c.t m →
    ∀ N, ∀ x ∈ range N, x + windowSpan d k ≤ N →
      (∀ i < d, c.ordinary m (x+i) d k) →
      Nonempty (LocalWindow θ (X N) b m x d k (exception β m))

theorem Config.twice_le (c : Config) (m : ℕ) : 2*c.t m ≤ m := by
  have h : 2*(c.t m:ℝ) ≤ m := by
    linarith [c.t_le m, mul_le_mul_of_nonneg_right c.α_le (Nat.cast_nonneg m)]
  exact_mod_cast h

theorem Remaining.of_ordinary (hX : ∀ N, TwoValuedOn θ N (X N))
    (hdc : Decay c β θ.longConst) (hb : WindowBudget θ)
    (h : OrdinaryWindows c β θ X) : Remaining c θ X := by
  apply Remaining.of_windows hX
  intro b m d k hm hd hk ht
  have hk' : k ≤ m := ht.le.trans (c.twice_le m)
  refine ⟨⟨Remote.starts (Remote.period m) (windowSpan d k),
    (windowSpan d k:ℝ)/Remote.period m, exception β m, (Real.exp_pos _).le,
    Remote.density (Remote.period_pos m) _, ?_, ?_⟩⟩
  · intro a _
    have hs := hb a
    unfold Remote.supplement at hs
    linarith [Remote.charge hd hk' a, Remote.moment_charge hd a, hdc.window hd a]
  · intro N x hx hf hgood
    exact h b m d k hm hd hk ht N x hx hf (fun _ hi => Remote.ordinary c hx hgood hi)

theorem finish_ordinary (hc : Cutoffs c ε θ) (hr : WindowRoom c ε θ)
    (hdc : Decay c β θ.longConst) (hb : WindowBudget θ)
    (hf : ∀ N, FiniteBounds c ε A θ N (X N)) (h : OrdinaryWindows c β θ X) :
    ExperimentBounds ε A θ X :=
  finish hc hr hf (Remaining.of_ordinary (fun N => (hf N).values) hdc hb h)

#print axioms Remaining.of_ordinary
#print axioms finish_ordinary

end ForcedWord

end
