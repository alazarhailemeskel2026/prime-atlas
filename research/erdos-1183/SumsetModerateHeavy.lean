import SumsetModerateResidues
import SumsetModerateStability

/-!
# Growth from one heavy persistent atom

A singleton antichain gives two support points differing by the
atom's weight. For weight above kd these supply at least k extra
points. For weight above 2|T||U|D we also prove the second lower
bound on growth needed when a long progression of step D lies in U.
If the generating runs all have the same right endpoint, they fit
inside one interval of width |T+U|D. At least one of the two far
translates misses that interval. Otherwise we count two run tails.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
namespace SumsetModerate

variable {T U W : Finset ℤ} {a b y e : ℤ} {k l d D f : ℕ}

theorem atom_pair (H : Candidate) (p : H.carrier) :
    ∃ y, Run (supp H) 2 y (H.weight p) := by
  classical
  have h : WeightEqual.AC ({p} : Finset H.carrier) := by
    intro x hx z hz hne
    have hx' : x = p := mem_singleton.mp hx
    have hz' : z = p := mem_singleton.mp hz
    exact (hne (hx'.trans hz'.symm)).elim
  have hr := WeightEqual.equal_progression (a := H.weight) (d := H.weight p) h
    (fun x hx => congrArg H.weight (mem_singleton.mp hx))
  rw [card_singleton] at hr
  refine ⟨WeightedPoset.mass H.weight (WeightEqual.lower {p}), H.positive p, ?_⟩
  intro i hi
  exact mem_image.mpr ⟨_, hr (WeightEqual.mem_prog.mpr ⟨i, hi, rfl⟩), by simp⟩

theorem pair_growth (ht : Run T k a d) (hf : Run U 2 y f) (h : k*d < f) :
    T.card + k ≤ (maskSum T U).card := by
  obtain ⟨g, u, v, r⟩ := reduced_exists ht.1 hf.1
  have hku : k ≤ u := by
    by_contra! hlt
    exact h.not_ge (r.other_le.trans (Nat.mul_le_mul_right _ hlt.le))
  simpa only [min_eq_left hku, show 2-1 = (1 : ℕ) by decide, Nat.mul_one] using
    r.growth ht hf (by decide)

private theorem disjoint_translate {A : Finset ℤ} (ha : A ⊆ maskSum T U)
    (h : y ∈ U) (hd : Disjoint A (T.image (· + y))) :
    A.card + T.card ≤ (maskSum T U).card := by
  have ht : T.image (· + y) ⊆ maskSum T U := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_maskSum.mpr ⟨_, hx, _, h, rfl⟩
  have hh := card_le_card (union_subset ha ht)
  rwa [card_union_of_disjoint hd, card_image_of_injective _
    (show Function.Injective (fun x : ℤ => x+y) from fun _ _ he => add_right_cancel he)] at hh

private theorem far_translate {A : Finset ℤ} {R : ℤ}
    (hA : ∀ x ∈ A, e-R ≤ x ∧ x ≤ e) (ht : ∀ x ∈ T, x+b ∈ A)
    (hf : Run U 2 y f) (hr : 2*R < f) :
    ∃ v ∈ U, Disjoint A (T.image (· + v)) := by
  have h₁ : y ∈ U := hf.first (by decide)
  have h₂ : y + f ∈ U := by simpa using hf.2 1 (by decide)
  by_cases hd : Disjoint A (T.image (· + y))
  · exact ⟨y, h₁, hd⟩
  obtain ⟨w, hw, hm⟩ := not_disjoint_iff.mp hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
  refine ⟨y+f, h₂, disjoint_left.mpr ?_⟩
  intro z hz hz'
  obtain ⟨t, ht', rfl⟩ := mem_image.mp hz'
  have hw' := hA _ hw
  have hz'' := hA _ hz
  have hx' := hA _ (ht x hx)
  have ht'' := hA _ (ht t ht')
  omega

private theorem same_end_growth (R : Runs T (maskSum T U) b D l) (ht : T.Nonempty)
    (hf : Run U 2 y f) (h : 2*((maskSum T U).card*D) < f)
    (he : ∀ x ∈ T, R.endpoint x = e) :
    T.card + (l-1) + T.card ≤ (maskSum T U).card := by
  let V := maskSum T U
  let L := (V.card : ℤ) * D
  let A := V.filter (fun x => e-L ≤ x ∧ x ≤ e)
  have hA : A ⊆ maskSum T U := filter_subset _ _
  have hcover (x : ℤ) (hx : x ∈ T) : Run A (R.last x + 1) (x+b) D := by
    have hrun := R.cover x hx
    have hm : R.last x + 1 ≤ V.card := hrun.card
    have he' := he x hx
    unfold Runs.endpoint at he'
    refine ⟨hrun.1, ?_⟩
    intro i hi
    have ha : (R.last x : ℤ)*D ≤ L := by
      unfold L
      exact_mod_cast Nat.mul_le_mul_right D (show R.last x ≤ V.card by omega)
    have hb : (i : ℤ)*D ≤ (R.last x : ℤ)*D := by
      exact_mod_cast Nat.mul_le_mul_right D (show i ≤ R.last x by omega)
    have hc : (0 : ℤ) ≤ i*(D : ℤ) := by positivity
    exact mem_filter.mpr ⟨hrun.2 i hi, by omega, by omega⟩
  let R' : Runs T A b D l := ⟨R.last, R.lower, hcover,
    fun x hx hy => R.stop x hx (hA hy)⟩
  obtain ⟨x, hx⟩ := ht
  have he' : 1 ≤ R'.ends.card := card_pos.mpr ⟨_, R'.endpoint_mem hx⟩
  have hg := (Nat.add_le_add_left (Nat.le_mul_of_pos_left (l-1) he') _).trans R'.growth
  have hL : 2*L < f := by unfold L V; exact_mod_cast h
  obtain ⟨v, hv, hd⟩ := far_translate (T := T) (e := e) (A := A) (R := L)
    (fun _ hm => (mem_filter.mp hm).2) (b := b)
    (fun z hz => (hcover z hz).first (Nat.succ_pos _)) hf hL
  exact (Nat.add_le_add_right hg T.card).trans (disjoint_translate hA hv hd)

/-- In gap notation this is G₁-l ≥ k/2-1. -/
theorem heavy_gap (ht : Run T k a d) (hk : 0 < k)
    (hs : Run U l b D) (hl : 0 < l) (hf : Run U 2 y f) (hkd : k*d < f)
    (hwide : 2*(T.card*U.card*D) < f) :
    2*T.card + k + 2*l ≤ 2*(maskSum T U).card + 2 := by
  have hstart := ht.first hk
  have hg := pair_growth ht hf hkd
  obtain ⟨R⟩ := runs_exist hl hs T
  by_cases h : ∀ x ∈ T, R.endpoint x = R.endpoint a
  · have hsize := Nat.mul_le_mul_right D (maskSum_card T U)
    have hbound := (Nat.mul_le_mul_left 2 hsize).trans_lt hwide
    have hh := same_end_growth R ⟨a, hstart⟩ hf hbound h
    have := ht.card
    omega
  · push_neg at h
    obtain ⟨x, hx, he⟩ := h
    have he' : 2 ≤ R.ends.card := by
      have hh := card_le_card (insert_subset (R.endpoint_mem hx)
        (singleton_subset_iff.mpr (R.endpoint_mem hstart)))
      rwa [card_insert_of_notMem (by simpa using he), card_singleton] at hh
    have hh := (Nat.add_le_add_left (Nat.mul_le_mul_right (l-1) he') _).trans R.growth
    omega

#print axioms atom_pair
#print axioms pair_growth
#print axioms heavy_gap
end SumsetModerate
