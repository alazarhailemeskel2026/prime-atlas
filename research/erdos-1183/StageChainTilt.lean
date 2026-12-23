import StageChainRecord

/-!
# Combining the gains of two records

When the running support is R and a local row S overlaps it on at most
three sites, deleting repeated factors costs at most eight. For an external
row injective in the reversal blocks, delete instead every occurrence in a
block meeting R. The remaining external sites are isolated even if R itself
is not separated. All other external rows use the unrestricted product bound.

These estimates are uniform in the current product, including its arbitrary
coefficients. They need the two means from the finite signing law, and no
independence assumption on the decisions.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain
open PredictableSigns

variable {V β : Type} [LinearOrder V] {R S U : Finset V} {a b : V → ℝ}
  {g : Decision V} {A E : Finset (Config V)} {q : V → β} {τ : ℝ}

omit [LinearOrder V] in
theorem Bounded.positive (ha : Bounded a) (g : Decision V) (R : Finset V)
    (x : Config V) : 0 ≤ gain g a R x := gain_nonneg (fun v _ => ha v) g x

omit [LinearOrder V] in
theorem Bounded.gain_le (ha : Bounded a) (g : Decision V) (R : Finset V)
    (x : Config V) : gain g a R x ≤ (2 : ℝ)^R.card := by
  have bound (v : V) : 0 ≤ 1 + a v * Z g v x ∧ 1 + a v * Z g v x ≤ 2 := by
    obtain ⟨hl,hu⟩ := ha v
    unfold Z raw
    split_ifs <;> constructor <;> linarith
  calc
    _ ≤ ∏ _v ∈ R, (2:ℝ) := prod_le_prod (fun v _ => (bound v).1) (fun v _ => (bound v).2)
    _ = _ := by simp

theorem combine (ha : Bounded a) (hb : Bounded b)
    (hu : U ⊆ S) (hd : Disjoint R U) {d : ℕ} (h : (S \ U).card ≤ d) :
    ∃ c, Bounded c ∧ ∀ (g : Decision V) (x : Config V),
      gain g a R x * gain g b S x ≤ (2:ℝ)^d * gain g c (R ∪ U) x := by
  let c := fun v => if v ∈ R then a v else b v
  refine ⟨c, ?_, ?_⟩
  · intro v
    dsimp [c]
    split
    · exact ha v
    · exact hb v
  intro g x
  have he : gain g c (R ∪ U) x = gain g a R x * gain g b U x := by
    unfold gain
    rw [prod_union hd]
    congr 1
    · exact prod_congr rfl fun v hv => by simp [c,hv]
    · exact prod_congr rfl fun v hv => by simp [c,disjoint_right.mp hd hv]
  have split : gain g b S x = gain g b (S \ U) x * gain g b U x :=
    (prod_sdiff hu).symm
  rw [split,he,mul_left_comm]
  exact mul_le_mul_of_nonneg_right
    ((hb.gain_le g (S \ U) x).trans (pow_le_pow_right₀ (by norm_num) h))
    (mul_nonneg (ha.positive g R x) (hb.positive g U x))

theorem combine_sites (ha : Bounded a) (hb : Bounded b)
    {d : ℕ} (h : (S ∩ R).card ≤ d) :
    ∃ c, Bounded c ∧ ∀ (g : Decision V) (x : Config V),
      gain g a R x * gain g b S x ≤ (2:ℝ)^d * gain g c (R ∪ S) x := by
  have he : S \ (S \ R) = S ∩ R := by
    ext u
    simp only [mem_sdiff, mem_inter]
    tauto
  have hu : R ∪ (S \ R) = R ∪ S := by
    ext u
    simp only [mem_union, mem_sdiff]
    tauto
  obtain ⟨c,hc,hh⟩ := combine ha hb (sdiff_subset : S \ R ⊆ S)
    (R := R) (d := d) (disjoint_left.mpr (fun _ hv hu => (mem_sdiff.mp hu).2 hv))
    (by rw [he]; exact h)
  rw [hu] at hh
  exact ⟨c,hc,hh⟩

theorem separate (q : V → β) (R S : Finset V) (hs : Set.InjOn q S) :
    ∃ U ⊆ S, Disjoint R U ∧ (S \ U).card ≤ R.card ∧ Isolated q R U := by
  let U := S.filter fun v => q v ∉ R.image q
  have hu : U ⊆ S := filter_subset _ _
  have hn (v : V) (hv : v ∈ U) (u : V) (hu : u ∈ R) : q u ≠ q v :=
    fun he => (mem_filter.mp hv).2 (mem_image.mpr ⟨u,hu,he⟩)
  refine ⟨U, hu, disjoint_left.mpr (fun v hv hu => hn v hu v hv rfl), ?_, ?_⟩
  · have hi : (S \ U).image q ⊆ R.image q := by
      intro b hb
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      by_contra h
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)
    have hinj : Set.InjOn q (↑(S \ U) : Set V) :=
      fun _ hv _ hw => hs (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hi).trans card_image_le
  · intro v hv u hw he
    rcases mem_union.mp hw with h|h
    · exact (hn v hv u h he).elim
    exact hs (hu h) (hu hv) he

/-- The two estimates required from the conditioned signing law. -/
structure Moments (A : Finset (Config V)) (g : Decision V) (q : V → β) (τ : ℝ) : Prop where
  ne : A.Nonempty
  nonneg : 0 ≤ τ
  unrestricted : ∀ R a, (∀ v ∈ R, -1 ≤ a v ∧ a v ≤ 1) →
    mean A (gain g a R) ≤ Real.exp (2 * τ * R.card)
  isolated : ∀ R U a, Isolated q R U → (∀ v ∈ R ∪ U, -1 ≤ a v ∧ a v ≤ 1) →
    mean A (gain g a (R ∪ U)) ≤ Real.exp (2 * τ * R.card)

def penalty (q : V → β) (τ : ℝ) (S : Finset V) : ℝ :=
  if Set.InjOn q S then 1 else Real.exp (2 * τ * S.card)

omit [LinearOrder V] in
theorem penalty_pos (q : V → β) (τ : ℝ) (S : Finset V) : 0 < penalty q τ S := by
  unfold penalty
  split
  · exact zero_lt_one
  · exact Real.exp_pos _

omit [LinearOrder V] in
theorem penalty_le (q : V → β) {τ : ℝ} (hτ : 0 ≤ τ) (S : Finset V) :
    penalty q τ S ≤ Real.exp (2 * τ * S.card) := by
  unfold penalty
  split
  · exact Real.one_le_exp_iff.mpr (by positivity)
  · exact le_rfl

theorem Moments.sum_le (H : Moments A g q τ) (hE : E ⊆ A) (ha : Bounded a)
    {C : ℝ} (hm : mean A (gain g a R) ≤ C) :
    ∑ x ∈ E, gain g a R x ≤ C * A.card := by
  have hc : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr H.ne)
  exact (sum_le_sum_of_subset_of_nonneg hE (fun x _ _ => ha.positive g R x)).trans
    ((div_le_iff₀ hc).mp hm)

theorem Moments.raw (H : Moments A g q τ) (hE : E ⊆ A) (ha : Bounded a)
    (R : Finset V) :
    ∑ x ∈ E, gain g a R x ≤ Real.exp (2 * τ * R.card) * A.card :=
  H.sum_le hE ha (H.unrestricted R a (fun v _ => ha v))

/-- This is the single terminal charge for an external row, with the cost
of collisions separated from the cost at the retained sites. -/
theorem Moments.terminal (H : Moments A g q τ) (hE : E ⊆ A)
    (ha : Bounded a) (hb : Bounded b) (R S : Finset V) :
    ∑ x ∈ E, gain g a R x * gain g b S x ≤
      2 ^ R.card * (Real.exp (2 * τ * R.card) * penalty q τ S * A.card) := by
  unfold penalty
  by_cases hs : Set.InjOn q S
  · rw [if_pos hs, mul_one]
    obtain ⟨U,hu,hd,hc,hi⟩ := separate q R S hs
    obtain ⟨c,hb',he⟩ := combine ha hb hu hd hc
    calc
      _ ≤ ∑ x ∈ E, (2:ℝ) ^ R.card * gain g c (R ∪ U) x :=
        sum_le_sum fun x _ => he g x
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (H.sum_le hE hb' (H.isolated R U c hi (fun v _ => hb' v))) (by positivity)
  · rw [if_neg hs, ← Real.exp_add]
    have hc : (S ∩ R).card ≤ R.card := card_le_card inter_subset_right
    obtain ⟨c,hb',he⟩ := combine_sites ha hb hc
    have hs' : 2 * τ * ((R ∪ S).card : ℝ) ≤ 2 * τ * R.card + 2 * τ * S.card := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le R S)
        (mul_nonneg (by norm_num) H.nonneg)
    calc
      _ ≤ ∑ x ∈ E, (2:ℝ) ^ R.card * gain g c (R ∪ S) x :=
        sum_le_sum fun x _ => he g x
      _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (H.raw hE hb' (R ∪ S)).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs') (Nat.cast_nonneg _))

#print axioms combine_sites
#print axioms separate
#print axioms Moments.terminal

end StageChain
