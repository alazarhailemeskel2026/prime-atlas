import GeoLabelNormWords

/-!
# Enlarged data on heavy sites

For a fixed slow word and a prescribed enlarged anchor, the norm word
and the auxiliary data on heavy sites have a sublinear bit cost.
The assumptions on the slow word are an equal pair at distance
O(m^0.96), at most T m^0.96 represented heavy letters, and refinement
of the geometric observations. Only the high norm and auxiliary tails
need to be constant along each word. Counting the slow words themselves
is separate.
-/

set_option autoImplicit false

namespace GeoLabel

open Filter ForcedWord Finset Real
open scoped Classical

noncomputable section

variable {β : Type} {slow : ℕ → β} {j₀ k m : ℕ} {F : Aux β}
variable {T D : ℝ} {P : ℕ × ℕ → Prop}

theorem reading_site (ℓ x d i : ℕ) :
    reading ℓ (x+i*d:ℕ) 0 0 = reading ℓ x d i := by
  have he : (samples ℓ (x+i*d:ℕ) 0).ticks (↑(0:ℕ)) = (samples ℓ x d).ticks i := by
    rw [ticks_eq, ticks_eq]
    simp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext t
    simp only [reading,xObs,MatrixLabel.Grid.cell,he]
  · funext t
    simp only [reading,yObs,he]
  · simp only [reading,bit,MatrixLabel.Grid.parity,he]

theorem Refines.short (h : Refines slow j₀) {x d : ℕ}
    (hg : Gap slow D m k x d) : ShortRepeat D m k j₀ x d := by
  obtain ⟨i,j,hij,hj,hg,he⟩ := hg
  refine ⟨i,j,hij,hj,hg,?_⟩
  intro r hr
  rw [← reading_site (index r) x d i, ← reading_site (index r) x d j]
  exact h _ _ he r hr

/-- The short-pair assertion uses just one enlarged anchor and no
prescription of the rest of the slow word. -/
theorem repeated_norms (T D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {β : Type} (slow : ℕ → β) (j₀ : ℕ) (F : Aux β)
      (k : ℕ) (P : ℕ × ℕ → Prop),
      (∀ j ≥ j₀, Large (index j)) → Refines slow j₀ → (k:ℝ) ≤ T*m →
      (∀ a, P a → Gap slow D m k a.1 a.2) →
      (∀ a, P a → ∀ j ≥ j₀, (m:ℝ)^(1.001:ℝ) < index j →
        ∀ z < k, sphere (index j) (a.1+z*a.2) = sphere (index j) a.1) →
      ∀ v : Enlarged β j₀, (∀ a, P a → ∃ i < k, extend slow j₀ F (a.1+i*a.2) = v) →
      Bits P (fun a => normWords j₀ k a.1 a.2) (ε*m) := by
  filter_upwards [eventually_norm_words (α:=ℕ × ℕ) T D he] with m hm
  intro β slow j₀ F k P hL href hk hg hh v hv
  apply hm k j₀ hk hL Prod.fst Prod.snd P (fun a ha => href.short (hg a ha))
  intro j hj hu a ha b hb
  have h (z) (hz : P z) (i : Fin k) : sphere (index j) (z.1+i.val*z.2) = v.2.1 j hj := by
    obtain ⟨l,hl,he⟩ := hv z hz
    rw [hh z hz j hj hu i.val i.isLt, ← hh z hz j hj hu l hl]
    exact congrArg (fun t : Enlarged β j₀ => t.2.1 j hj) he
  funext i
  exact congrArg Nat.cast ((h a ha i).trans (h b hb i).symm)

private structure Common (slow : ℕ → β) (j₀ : ℕ) (F : Aux β) (m k : ℕ)
    (P : ℕ × ℕ → Prop) (v : Enlarged β j₀) : Prop where
  same : ∀ a, P a → ∀ b, P b → ∀ i < k,
    slow (a.1+i*a.2) = slow (b.1+i*b.2)
  high : ∀ a, P a → TailFixed slow j₀ F m k a.1 a.2
  anchor : ∀ a, P a → ∃ i < k, extend slow j₀ F (a.1+i*a.2) = v

namespace Common

variable {v : Enlarged β j₀} (h : Common slow j₀ F m k P v)

include h

private theorem same_sites {a b : ℕ × ℕ} (ha : P a) (hb : P b) :
    heavy slow m a.1 a.2 k = heavy slow m b.1 b.2 k := by
  unfold heavy
  apply filter_congr
  intro i hi
  have he : ((range k).filter fun l => slow (a.1+l*a.2) = slow (a.1+i*a.2)) =
      ((range k).filter fun l => slow (b.1+l*b.2) = slow (b.1+i*b.2)) := by
    apply filter_congr
    intro l hl
    rw [h.same a ha b hb i (mem_range.mp hi),h.same a ha b hb l (mem_range.mp hl)]
  rw [he]

private theorem norm_tail (j : ℕ) (hj : j₀ ≤ j) (hu : (m:ℝ)^(1.001:ℝ) < index j)
    (a) (ha : P a) (b) (hb : P b) :
    sphereWord (index j) a.1 a.2 k = sphereWord (index j) b.1 b.2 k := by
  have hh (z) (hz : P z) (i : Fin k) : sphere (index j) (z.1+i.val*z.2) = v.2.1 j hj := by
    obtain ⟨l,hl,he⟩ := h.anchor z hz
    rw [(h.high z hz).1 j hj hu i.val i.isLt, ← (h.high z hz).1 j hj hu l hl]
    exact congrArg (fun t : Enlarged β j₀ => t.2.1 j hj) he
  funext i
  exact congrArg Nat.cast ((hh a ha i).trans (hh b hb i).symm)

private theorem aux_tail (J : Finset ℕ) (hJ : ∀ i ∈ J, i < k)
    (j : ℕ) (hj : F.first ≤ j) (hu : (m:ℝ)^(1.001:ℝ) < ((2^j:ℕ):ℝ))
    (a) (ha : P a) (b) (hb : P b) :
    F.word slow J a.1 a.2 j = F.word slow J b.1 b.2 j := by
  have hh (z) (hz : P z) (i : ↥J) : F.label slow j (z.1+i.val*z.2) = v.2.2 j := by
    obtain ⟨l,hl,he⟩ := h.anchor z hz
    rw [(h.high z hz).2 j hj hu i.val (hJ i.val i.property), ← (h.high z hz).2 j hj hu l hl]
    exact congrArg (fun t : Enlarged β j₀ => t.2.2 j) he
  exact funext fun i => (hh a ha i).trans (hh b hb i).symm

private theorem determines (J : Finset ℕ)
    (hJ : ∀ a, P a → heavy slow m a.1 a.2 k = J)
    (a) (ha : P a) (b) (hb : P b)
    (he : (normWords j₀ k a.1 a.2, fun j (_ : F.first ≤ j) => F.word slow J a.1 a.2 j) =
      (normWords j₀ k b.1 b.2, fun j (_ : F.first ≤ j) => F.word slow J b.1 b.2 j)) :
    selected slow j₀ F m k a = selected slow j₀ F m k b := by
  obtain ⟨hn,hf⟩ := Prod.mk.inj he
  simp only [selected,hJ a ha,hJ b hb]
  congr 1
  funext i
  by_cases hi : i.val ∈ J
  · rw [if_pos hi,if_pos hi]
    apply congrArg some
    refine Prod.ext (h.same a ha b hb i.val i.isLt) (Prod.ext ?_ ?_)
    · funext j hj
      exact Int.ofNat_inj.mp (congrFun (congrFun (congrFun hn j) hj) i)
    · funext j
      by_cases hj : F.first ≤ j
      · exact congrFun (congrFun (congrFun hf j) hj) ⟨i.val,hi⟩
      · simp only [extend, Aux.label, if_neg hj]
  · rw [if_neg hi,if_neg hi]

end Common

theorem heavy_cost (ht : 0 < T) (hm : 32 ≤ m) (hst : StableRange T D m)
    (hL : ∀ j ≥ j₀, Large (index j)) (href : Refines slow j₀)
    (hk : (k:ℝ) ≤ T*m) (hk' : k+2 ≤ m^2)
    (hs : ∀ a, P a → ∀ b, P b → ∀ i < k, slow (a.1 + i*a.2) = slow (b.1 + i*b.2))
    (hh : ∀ a, P a → TailFixed slow j₀ F m k a.1 a.2)
    (hg : ∀ a, P a → Gap slow D m k a.1 a.2)
    (hw : ∀ a, P a → HeavyCard slow T m k a.1 a.2)
    (v : Enlarged β j₀) (hv : ∀ a, P a → ∃ i < k, extend slow j₀ F (a.1 + i*a.2) = v) :
    Bits P (selected slow j₀ F m k) ((normRate+Aux.rate T) * (m:ℝ)^(0.998:ℝ)) := by
  by_cases hz : ∃ z, P z
  · obtain ⟨z,hz⟩ := hz
    have h : Common slow j₀ F m k P v := ⟨hs,hh,hv⟩
    let J := heavy slow m z.1 z.2 k
    let W := J.image fun i => slow (z.1+i*z.2)
    have hJ (i) (hi : i ∈ J) : i < k := mem_range.mp (mem_filter.mp hi).1
    have h₁ := norm_words (P:=P) hm (by omega : k ≤ m^2) hk hst hL Prod.fst Prod.snd
      (fun a ha => href.short (hg a ha)) h.norm_tail
    have h₂ := F.all_bits (P:=P) slow J W Prod.fst Prod.snd (by omega : 16 ≤ m) hk' ht hJ
      (hw z hz) (fun a ha i hi => mem_image.mpr ⟨i,hi,hs z hz a ha i (hJ i hi)⟩)
      (fun a ha b hb i hi => hs a ha b hb i (hJ i hi)) (h.aux_tail J hJ)
    apply ((h₁.pair h₂).determines (h.determines J (fun _ ha => h.same_sites ha hz))).bound
    rw [add_mul]
    have hr : 0 ≤ Aux.rate T := by
      have := sparseRate_pos
      unfold Aux.rate
      positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega) : 1 ≤ (m:ℝ))
        (by norm_num)) hr)
  · exact ⟨0,⟨∅,by simp,fun a ha => (hz ⟨a,ha⟩).elim⟩,by rw [Nat.cast_zero]; positivity⟩

theorem heavy_bits {T D ε : ℝ} (ht : 0 < T) (_hd : 0 < D) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, HeavyEstimate T D ε m := by
  filter_upwards [eventually_ge_atTop 32, eventually_stable_range T D,
    eventually_small (C:=normRate+Aux.rate T) he,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T+1))]
    with m hm hs hp hT
  intro β slow j₀ F k P hL href hk hw hh hg hc v hv
  have hm' : (32:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : k+2 ≤ m^2 := by
    have he' : (k:ℝ)+2 ≤ (m:ℝ)^2 := by
      linarith only [hm', hk, mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg m)]
    exact_mod_cast he'
  exact (heavy_cost ht hm hs hL href hk hk' hw hh hg hc v hv).bound hp

#print axioms reading_site
#print axioms repeated_norms
#print axioms heavy_cost
#print axioms heavy_bits

end
end GeoLabel
