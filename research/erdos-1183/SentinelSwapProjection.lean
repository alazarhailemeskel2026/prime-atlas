import SentinelSwapLocal

/-!
# Uniform marginals and separated products

`System.Hyp.calibration` proves the first lemma of the separation section.
It uses only the individual two-copy mixture bounds under independent
uniform symbols, the incidence and weight hypotheses, and translation
invariance. The class map need not be surjective. The result works for any
finite additive group, in particular for a cyclic alphabet of order at
least three. The coefficient 1 + |G| equals 1 + 1/p with p = 1/|G|.
`System.calibration_collection` also covers an arbitrary set of forbidden
indices when the incidence bounds hold for every finite subfamily.

The finite sum argument groups words by their symbols at all previously
tested sites. Each remaining factor is bounded conditionally on a group
of words with those symbols prescribed. The final comparison restores all
the constraints meeting the test set more than once.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelSwap
open Real Finset
open scoped Classical

variable {V G E C : Type}

def mean {α : Type} (B : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ B, f x) / B.card

theorem mean_nonneg {α : Type} (B : Finset α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ mean B f := div_nonneg (sum_nonneg (fun x _ => h x)) (Nat.cast_nonneg _)

theorem mean_site [Fintype G] (B : Finset (Word V G)) (v : V) (f : G → ℝ) :
    mean B (fun x => f (x v)) = ∑ g : G, prob B (fun x => x v = g) * f g := by
  unfold mean
  rw [← Finset.sum_fiberwise' B (fun x => x v) f, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro g _
  rw [prob_eq, sum_const, nsmul_eq_mul, div_mul_eq_mul_div, div_eq_mul_inv]

namespace System
variable [Fintype V] [Fintype G] [AddGroup G]

/-- Conditioning on J can be performed by collecting all words that agree
after zeroing the other positions. Every nonnegative function of J can be
carried through the one-site estimate. -/
private theorem drop_factor (L : System V G E) (H : Finset E) (J : Finset V)
    (R g : Word V G → ℝ) (K : ℝ) (hr : ∀ x, 0 ≤ R x)
    (hlocal : ∀ s x, Pins J s x → R x = R s)
    (h : ∀ s, (∑ x ∈ L.fixed H J s, g x) ≤ K * (L.fixed H J s).card) :
    (∑ x ∈ L.good H, g x * R x) ≤ K * ∑ x ∈ L.good H, R x := by
  let π : Word V G → Word V G := fun x i => if i ∈ J then x i else 0
  let A := (L.good H).image π
  have hm : ∀ x ∈ L.good H, π x ∈ A := fun _ hx => mem_image_of_mem π hx
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm R, mul_sum]
  apply sum_le_sum
  intro s hs
  have he : (L.good H).filter (fun x => π x = s) = L.fixed H J s := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hs
    ext x
    simp only [mem_filter, mem_good, mem_fixed]
    refine and_congr_right fun _ => ⟨fun he i hi => ?_, fun hp => ?_⟩
    · have hi' := congrFun he i
      simpa only [π, if_pos hi] using hi'
    · funext i
      by_cases hi : i ∈ J
      · simpa only [π, if_pos hi] using hp i hi
      · simp only [π, if_neg hi]
  rw [he]
  have hconst : ∀ x ∈ L.fixed H J s, R x = R s :=
    fun x hx => hlocal s x ((L.mem_fixed H J s x).mp hx).2
  calc
    _ = (∑ x ∈ L.fixed H J s, g x) * R s := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [hconst x hx]
    _ ≤ K * (L.fixed H J s).card * R s := mul_le_mul_of_nonneg_right (h s) (hr s)
    _ = _ := by
      rw [mul_assoc, sum_congr rfl hconst, sum_const, nsmul_eq_mul]

/-- Chain rule for nonnegative functions, in unnormalized form. -/
private theorem product_chain (L : System V G E) (H : Finset E) (T : Finset V)
    (f : V → G → ℝ) (K : V → ℝ) (hf : ∀ i ∈ T, ∀ g, 0 ≤ f i g)
    (hk : ∀ i ∈ T, 0 ≤ K i)
    (h : ∀ J ⊆ T, ∀ s, ∀ i ∈ T, i ∉ J →
      (∑ x ∈ L.fixed H J s, f i (x i)) ≤ K i * (L.fixed H J s).card) :
    ∀ J ⊆ T, (∑ x ∈ L.good H, ∏ i ∈ J, f i (x i)) ≤
      (∏ i ∈ J, K i) * (L.good H).card := by
  intro J
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    intro hj
    have hiT := hj (mem_insert_self i J)
    have hjT := (subset_insert i J).trans hj
    let R := fun x : Word V G => ∏ j ∈ J, f j (x j)
    have hr (x) : 0 ≤ R x := prod_nonneg fun j h => hf j (hjT h) _
    have hloc (s x) (hp : Pins J s x) : R x = R s :=
      prod_congr rfl fun j h => congrArg (f j) (hp j h)
    simp only [prod_insert hi]
    rw [mul_assoc]
    refine (L.drop_factor H J R (fun x => f i (x i)) (K i) hr hloc
      (fun s => h J hjT s i hiT hi)).trans ?_
    exact mul_le_mul_of_nonneg_left (ih hjT) (hk i hiT)

variable {L : System V G E} {F : Finset E} {w : E → ℝ} {c τ W : ℝ}

namespace Hyp
variable (h : L.Hyp F w c τ)
include h

/-- The two-sided one-site comparison for any subfamily with at most one
pin per support. This is stronger than the upper bound used below. -/
theorem conditional (hs : L.Symmetric F) (cl : V → C) (hc : L.Crossing F w W cl)
    (H : Finset E) (hh : H ⊆ F) (J : Finset V) (hl : L.Light H J)
    (s : Word V G) (v : V) (hj : ∀ j ∈ J, cl v ≠ cl j) (g : G) :
    |prob (L.fixed H J s) (fun x => x v = g) - 1 / (Fintype.card G : ℝ)| ≤
      exp (-W / 2) := by
  have hsym : L.Symmetric H := fun a ha => hs a (hh ha)
  have hcross : L.Crossing H w W cl := fun a ha => hc a (hh ha)
  exact (L.swap H hsym J s (h.fixed_nonempty J s H hh hl) v g).trans
    (L.collision_bound H J w W cl (h.active_bound J s H hh hl)
      (fun a ha => h.weight_nonneg a (hh ha)) (h.step_bound hh) hcross v hj)

private theorem conditional_sum (hs : L.Symmetric F) (cl : V → C)
    (hc : L.Crossing F w W cl) (H : Finset E) (hh : H ⊆ F)
    (J : Finset V) (hl : L.Light H J) (s : Word V G) (v : V)
    (hj : ∀ j ∈ J, cl v ≠ cl j) (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) :
    (∑ x ∈ L.fixed H J s, f (x v)) ≤
      exp (Fintype.card G * exp (-W / 2)) * mean (L.good F) (fun x => f (x v)) *
      (L.fixed H J s).card := by
  have hpos := card_pos_real (h.fixed_nonempty J s H hh hl)
  apply (div_le_iff₀ hpos).mp
  change mean (L.fixed H J s) (fun x => f (x v)) ≤ _
  rw [mean_site, mean_site, mul_sum]
  apply sum_le_sum
  intro g _
  rw [← mul_assoc, L.uniform F hs (h.good_nonempty F Subset.rfl) v g]
  apply mul_le_mul_of_nonneg_right _ (hf g)
  have hcond := (le_abs_self _).trans (h.conditional hs cl hc H hh J hl s v hj g)
  let N := (Fintype.card G : ℝ)
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  calc
    _ ≤ exp (-W / 2) + 1 / N := sub_le_iff_le_add.mp hcond
    _ = (N * exp (-W / 2) + 1) * (1 / N) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)

/-- The product projection with the exact coefficient from the cyclic
construction. T need only meet each class at most once. -/
theorem projection (hs : L.Symmetric F) (cl : V → C) (hw : 0 ≤ W)
    (hc : L.Crossing F w W cl) (T : Finset V) (ht : Set.InjOn cl T)
    (f : V → G → ℝ) (hf : ∀ i ∈ T, ∀ g, 0 ≤ f i g) :
    mean (L.good F) (fun x => ∏ i ∈ T, f i (x i)) ≤
      exp ((1 + Fintype.card G) * T.card * exp (-W / 2)) *
        ∏ i ∈ T, mean (L.good F) (fun x => f i (x i)) := by
  let H := L.unmarked F T
  have hh : H ⊆ F := filter_subset _ _
  let m := fun i => mean (L.good F) (fun x => f i (x i))
  let q := (Fintype.card G : ℝ) * exp (-W / 2)
  let K := fun i => exp q * m i
  have hk (i) (hi : i ∈ T) : 0 ≤ K i :=
    mul_nonneg (exp_pos _).le (mean_nonneg _ (fun x => hf i hi (x i)))
  have hcond (J : Finset V) (hj : J ⊆ T) (s : Word V G) (i : V)
      (hi : i ∈ T) (hin : i ∉ J) :
      (∑ x ∈ L.fixed H J s, f i (x i)) ≤ K i * (L.fixed H J s).card := by
    have hl := (L.unmarked_light F T).mono Subset.rfl hj
    refine h.conditional_sum hs cl hc H hh J hl s i ?_ (f i) (hf i hi)
    intro j hj' he
    exact hin ((ht hi (hj hj') he).symm ▸ hj')
  have hd : ((L.good H).card : ℝ) ≤
      exp (T.card * exp (-W / 2)) * (L.good F).card := by
    refine (h.good_deletion F Subset.rfl H hh).trans ?_
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (h.marked_budget hw cl hc T ht)) (Nat.cast_nonneg _)
  apply (div_le_iff₀ (card_pos_real (h.good_nonempty F Subset.rfl))).mpr
  calc
    _ ≤ ∑ x ∈ L.good H, ∏ i ∈ T, f i (x i) :=
      sum_le_sum_of_subset_of_nonneg (L.good_antitone hh)
        (fun x _ _ => prod_nonneg fun i hi => hf i hi _)
    _ ≤ _ := L.product_chain H T f K hf hk hcond T Subset.rfl
    _ ≤ (∏ i ∈ T, K i) * (exp (T.card * exp (-W / 2)) * (L.good F).card) :=
      mul_le_mul_of_nonneg_left hd (prod_nonneg hk)
    _ = _ := by
      unfold K
      rw [prod_mul_distrib, prod_const, ← exp_nat_mul, mul_mul_mul_comm, ← exp_add]
      rw [show T.card * q + T.card * exp (-W / 2) =
        (1 + Fintype.card G) * T.card * exp (-W / 2) by unfold q; ring]
      exact (mul_assoc _ _ _).symm

/-- The corresponding probability bound for every prescribed tuple. -/
theorem pin_bound (hs : L.Symmetric F) (cl : V → C) (hw : 0 ≤ W)
    (hc : L.Crossing F w W cl) (T : Finset V) (ht : Set.InjOn cl T) (s : Word V G) :
    prob (L.good F) (Pins T s) ≤
      exp ((1 + Fintype.card G) * T.card * exp (-W / 2)) *
        (1 / (Fintype.card G : ℝ)) ^ T.card := by
  let f : V → G → ℝ := fun i g => if g = s i then 1 else 0
  have hf (i : V) (_ : i ∈ T) (g : G) : 0 ≤ f i g := by
    unfold f
    split <;> norm_num
  have hprod (x : Word V G) :
      (∏ i ∈ T, f i (x i)) = if Pins T s x then 1 else 0 := by
    by_cases hp : Pins T s x
    · rw [if_pos hp]
      exact prod_eq_one fun i hi => if_pos (hp i hi)
    · rw [if_neg hp]
      unfold Pins at hp
      push_neg at hp
      obtain ⟨i, hi, hne⟩ := hp
      exact prod_eq_zero hi (if_neg hne)
  have hleft : mean (L.good F) (fun x => ∏ i ∈ T, f i (x i)) =
      prob (L.good F) (Pins T s) := by
    unfold mean
    simp_rw [hprod]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, prob_eq]
  have hright (i) : mean (L.good F) (fun x => f i (x i)) = 1 / (Fintype.card G : ℝ) := by
    rw [← L.uniform F hs (h.good_nonempty F Subset.rfl) i (s i)]
    unfold mean f
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, prob_eq]
  have hbound := h.projection hs cl hw hc T ht f hf
  rw [hleft] at hbound
  simpa only [hright, prod_const] using hbound

/-- Full uniform-marginals and separated-products lemma. -/
theorem calibration (hs : L.Symmetric F) :
    (L.good F).Nonempty ∧
    (∀ v : V, ∀ g : G, prob (L.good F) (fun x => x v = g) =
      1 / (Fintype.card G : ℝ)) ∧
    (∀ {D : Type} (cl : V → D) (W : ℝ), 0 ≤ W → L.Crossing F w W cl →
      ∀ T : Finset V, Set.InjOn cl T → ∀ f : V → G → ℝ,
      (∀ i ∈ T, ∀ g, 0 ≤ f i g) →
      mean (L.good F) (fun x => ∏ i ∈ T, f i (x i)) ≤
        exp ((1 + Fintype.card G) * T.card * exp (-W / 2)) *
          ∏ i ∈ T, mean (L.good F) (fun x => f i (x i))) := by
  have hp := h.good_nonempty F Subset.rfl
  exact ⟨hp, L.uniform F hs hp, fun cl _ hw hc => h.projection hs cl hw hc⟩

#print axioms conditional
#print axioms projection
#print axioms pin_bound
#print axioms calibration
end Hyp

/-- Avoidance for a possibly infinite family of event indices. -/
def avoiding (L : System V G E) (A : Set E) : Finset (Word V G) :=
  univ.filter fun x => ∀ a ∈ A, ¬L.bad a x

omit [AddGroup G] in
private theorem finite_witness (A : Set E) :
    ∃ F : Finset E, (F : Set E) ⊆ A ∧ L.good F = L.avoiding A := by
  let B : Finset (Word V G) := univ.filter fun x => ∃ a ∈ A, L.bad a x
  have hw (x : B) : ∃ a ∈ A, L.bad a x.val := (mem_filter.mp x.property).2
  let a := fun x : B => (hw x).choose
  let F := B.attach.image a
  have hf : (F : Set E) ⊆ A := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp (show b ∈ F from hb)
    exact (hw x).choose_spec.1
  refine ⟨F, hf, ?_⟩
  ext x
  simp only [mem_good, avoiding, mem_filter, mem_univ, true_and]
  constructor
  · intro h b hb hbad
    have hx : x ∈ B := mem_filter.mpr ⟨mem_univ _, b, hb, hbad⟩
    let y : B := ⟨x, hx⟩
    exact h (a y) (mem_image_of_mem a (mem_attach B y)) (hw y).choose_spec.2
  · exact fun h b hb => h b (hf hb)

/-- For arbitrary index sets it suffices to bound each finite incidence
sum by the same constant. One witness for each excluded word gives a
finite subfamily with exactly the same conditioned law. -/
theorem calibration_collection (A : Set E)
    (h : ∀ F : Finset E, (F : Set E) ⊆ A → L.Hyp F w c τ)
    (hs : ∀ a ∈ A, ∀ x (t : G), L.bad a (fun i => t + x i) ↔ L.bad a x) :
    (L.avoiding A).Nonempty ∧
    (∀ v : V, ∀ g : G, prob (L.avoiding A) (fun x => x v = g) =
      1 / (Fintype.card G : ℝ)) ∧
    (∀ {D : Type} (cl : V → D) (W : ℝ), 0 ≤ W →
      (∀ a ∈ A, ∀ i ∈ L.supp a, ∀ j ∈ L.supp a, cl i ≠ cl j → W ≤ w a) →
      ∀ T : Finset V, Set.InjOn cl T → ∀ f : V → G → ℝ,
      (∀ i ∈ T, ∀ g, 0 ≤ f i g) →
      mean (L.avoiding A) (fun x => ∏ i ∈ T, f i (x i)) ≤
        exp ((1 + Fintype.card G) * T.card * exp (-W / 2)) *
          ∏ i ∈ T, mean (L.avoiding A) (fun x => f i (x i))) := by
  obtain ⟨F, hf, he⟩ := finite_witness (L := L) A
  rw [← he]
  obtain ⟨hne, hu, hp⟩ := (h F hf).calibration (fun a ha => hs a (hf ha))
  exact ⟨hne, hu, fun cl W hw hc => hp cl W hw (fun a ha => hc a (hf ha))⟩

#print axioms calibration_collection
end System
end SentinelSwap
end
