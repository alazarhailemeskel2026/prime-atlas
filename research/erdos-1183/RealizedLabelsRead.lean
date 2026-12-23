import RealizedLabelsGrid
import RealizedLabelsGeometry
import SentinelGridMain

/-!
# Using the selected frequencies in a full window

A collision of two upper sentinel classes fixes the slow projection
at the designated dyadic index and the auxiliary bin at that index.
This supplies the reading hypothesis for the finite grid bound. All
earlier draws may contribute to the prescribed list of classes.
-/

set_option autoImplicit false
open GeoLabel Filter
open scoped Classical Topology
noncomputable section

namespace RealizedLabels

variable {σ γ V U R : Type} [Fintype σ]
  {N d k m origin C M₀ : ℕ} {L a : ℝ} {Q P : ℕ → ℕ}
  {S : Schedule} {M : Table σ γ} {W : WindowMoment.Schedule V U d k}

theorem dyadic_after (J : ℕ) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ((2^J:ℕ):ℝ) ≤ threshold m := by
  have ht : Tendsto threshold atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.mp (ht.eventually (eventually_ge_atTop _))

theorem position_real (origin : ℕ) (s : Fin d) (i : Fin k) :
    (position origin s i : ℝ) = SentinelGrid.argument origin s i := by
  simp only [position, SentinelGrid.argument, Nat.cast_add, Nat.cast_mul]

def row (S : Schedule) (M : Table σ γ) (N origin : ℕ) (s : Fin d) (i : Fin k) :=
  site N (slow S M) (position origin s i)

variable {T : SentinelGrid.Table R (Sites N (slow S M)) (Set (Sites N (slow S M)))}
  {hC : 9 ≤ C} {X : Draw S M N C}

private theorem selected_at (hC : 9 ≤ C) (X : Draw S M N C)
    {j : ℕ} (hj : S.dy ≤ j) (s : Fin d) (i : Fin k)
    (h : position origin s i < N) :
    ((selected S M hC X).label (slow S M) j (position origin s i) : ℤ) =
      SentinelGrid.aux X (2^j)
        (upper S M ((2^j:ℕ):ℝ) (row S M N origin s i))
        (SentinelGrid.argument origin s i) := by
  rw [row, selected_label S M hC X hj h, position_real]

theorem reads (H : Matches S M (selected S M hC X) Q P N origin m L W)
    (hkey : ∀ v, T.key m v = upper S M (SentinelGrid.index L m) v)
    (hdy : ((2^S.dy:ℕ):ℝ) ≤ threshold m)
    (hv : threshold m ≤ SentinelGrid.index L m) :
    T.Reads X L m origin W.regular (row S M N origin) W.upper := by
  intro s _ t _ i e
  have hs := position_lt H.fit s i
  have ht := position_lt H.fit t i
  have he := (H.sentinel s t i i).mp e
  let j := Nat.log 2 ⌊(m:ℝ)/L⌋₊
  have hp : (2:ℕ)^S.dy ≤ 2^j := Nat.cast_le.mp (hdy.trans hv)
  have hj : S.dy ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  rw [hkey, hkey]
  refine ⟨cl_upper S M (selected S M hC X) hs ht hv he, ?_⟩
  have ha := cl_aux S M (selected S M hC X) hs ht hj hv he
  exact (selected_at hC X hj s i hs).symm.trans
    ((congrArg (fun n : ℕ => (n : ℤ)) ha).trans (selected_at hC X hj t i ht))

theorem frequent (H : Matches S M (selected S M hC X) Q P N origin m L W)
    (hkey : ∀ v, T.key m v = upper S M (SentinelGrid.index L m) v)
    (hdy : ((2^S.dy:ℕ):ℝ) ≤ threshold m)
    (hg : SentinelGrid.Uniform T a L M₀ X) (hm : M₀ ≤ m)
    (hd : ForcedWord.AtScale m d) (hk : a*m ≤ k) (hc : 50000*k ≤ m)
    (hword : ∀ s, W.regular s → ∃ w, T.scale w = m ∧
      ∀ i : Fin k, row S M N origin s i ∈ T.letters w) :
    SentinelGrid.FrequentBound W.regular W.upper m (SentinelGrid.threshold m) := by
  obtain ⟨hv,hu⟩ := hg.visible m hm
  refine hg.bound hm hd.1.le hd.2 hk hc ?_ (reads H hkey hdy hv.le)
  refine ⟨hword, ?_⟩
  intro s hs i j he
  change T.key m (row S M N origin s i) = T.key m (row S M N origin s j) at he
  rw [hkey, hkey] at he
  exact H.regular s hs (upper_mono S M hu he)

#print axioms dyadic_after
#print axioms reads
#print axioms frequent

end RealizedLabels
