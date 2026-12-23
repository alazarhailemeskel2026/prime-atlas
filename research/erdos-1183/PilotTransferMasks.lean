import PilotTransfer
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Conditional expectations for finite shift masks

A finite set of integer sites carries independent signs of prescribed
probabilities. For a mask T on an interval we only need the union of
its translates, even when T contains very large or negative shifts.
Enlarging this domain leaves the conditional mean unchanged. This
allows several masks to be evaluated on one common sign experiment.

For T = {0} the law agrees exactly with the Bernoulli rank word used
by the transfer. The elementary bound for bounded interval lengths is
obtained by summing the exact probabilities of eligible ranks.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

abbrev Signs := ℤ → Bool

/-- A sign function is represented by the set of its positive positions. -/
def signs (U : Finset ℤ) : Signs := fun x => decide (x ∈ U)

def siteMass (P : Profile) (D U : Finset ℤ) : ℝ :=
  ∏ x ∈ D, colorProb (signs U x) (P x)

def siteMean (P : Profile) (D : Finset ℤ) (f : Signs → ℝ) : ℝ :=
  ∑ U ∈ D.powerset, siteMass P D U * f (signs U)

def DependsOn (D : Finset ℤ) (f : Signs → ℝ) : Prop :=
  ∀ w v, (∀ x ∈ D, w x = v x) → f w = f v

variable {D E T : Finset ℤ} {P : Profile} {N : ℕ} {l x : ℤ}
  {f g : Signs → ℝ}

theorem siteMass_nonneg (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (D U : Finset ℤ) :
    0 ≤ siteMass P D U := by
  apply prod_nonneg
  intro z _
  cases h : signs U z
  · exact sub_nonneg.mpr (hP z).2
  · exact (hP z).1

theorem siteMean_mono (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (D : Finset ℤ)
    (h : ∀ w, f w ≤ g w) : siteMean P D f ≤ siteMean P D g :=
  sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (h _) (siteMass_nonneg hP D U)

theorem siteMean_const_mul (P : Profile) (D : Finset ℤ) (c : ℝ) (f : Signs → ℝ) :
    siteMean P D (fun w => c * f w) = c * siteMean P D f := by
  unfold siteMean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem siteMean_sum {α : Type} (P : Profile) (D : Finset ℤ) (S : Finset α)
    (f : α → Signs → ℝ) :
    siteMean P D (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, siteMean P D (f i) := by
  unfold siteMean
  simp_rw [mul_sum]
  rw [sum_comm]

private theorem DependsOn.add_site (h : DependsOn D f) (P : Profile) (hx : x ∉ D) :
    siteMean P (insert x D) f = siteMean P D f := by
  unfold siteMean
  rw [sum_powerset_insert hx, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  have hn : x ∉ U := fun hm => hx (mem_powerset.mp hU hm)
  have ha : ∀ z ∈ D, signs (insert x U) z = signs U z := by
    intro z hz
    have hne : z ≠ x := fun he => hx (he ▸ hz)
    simp [signs, hne]
  have hz : siteMass P D (insert x U) = siteMass P D U := by
    apply prod_congr rfl
    intro z hZ
    rw [ha z hZ]
  have hp : siteMass P (insert x D) (insert x U) = P x * siteMass P D U := by
    rw [← hz]
    simp [siteMass, prod_insert hx, signs, colorProb]
  have hm : siteMass P (insert x D) U = (1 - P x) * siteMass P D U := by
    simp [siteMass, prod_insert hx, signs, colorProb, hn]
  rw [hp, hm, h _ _ ha]
  ring

/-- The finite conditional expectation is independent of the chosen
ambient sign set once it contains every relevant coordinate. -/
theorem DependsOn.enlarge (h : DependsOn D f) (P : Profile) (hDE : D ⊆ E) :
    siteMean P E f = siteMean P D f := by
  suffices hh : ∀ S : Finset ℤ, siteMean P (S ∪ D) f = siteMean P D f by
    simpa only [union_eq_left.mpr hDE] using hh E
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    rw [insert_union]
    by_cases hx : x ∈ S ∪ D
    · rwa [insert_eq_of_mem hx]
    · have h' : DependsOn (S ∪ D) f := fun w v he =>
        h w v (fun z hz => he z (mem_union_right _ hz))
      exact (h'.add_site P hx).trans ih

theorem siteMean_const (P : Profile) (D : Finset ℤ) (c : ℝ) :
    siteMean P D (fun _ => c) = c := by
  have h : DependsOn ∅ (fun _ => c) := fun _ _ _ => rfl
  rw [h.enlarge P (empty_subset D)]
  simp [siteMean, siteMass]

/-- Probability of a prescribed color on any selected subfamily of
the independent sites. -/
theorem siteMean_cylinder (P : Profile) (hDE : D ⊆ E) (b : Bool) :
    siteMean P E (fun w => if ∀ x ∈ D, w x = b then 1 else 0) =
      ∏ x ∈ D, colorProb b (P x) := by
  have h : DependsOn D (fun w => if ∀ x ∈ D, w x = b then 1 else 0) := by
    intro w v he
    have heq : (∀ z ∈ D, w z = b) ↔ (∀ z ∈ D, v z = b) :=
      ⟨fun hw z hz => (he z hz).symm.trans (hw z hz),
        fun hv z hz => (he z hz).trans (hv z hz)⟩
    simp only [heq]
  rw [h.enlarge P hDE]
  let U := if b then D else ∅
  have hu : U ⊆ D := by cases b <;> simp [U]
  have hb : ∀ z ∈ D, signs U z = b := by
    intro z hz
    cases b <;> simp [U, signs, hz]
  unfold siteMean
  rw [sum_eq_single_of_mem U (mem_powerset.mpr hu)]
  · simp only [if_pos hb, mul_one]
    apply prod_congr rfl
    intro z hz
    rw [hb z hz]
  · intro V hV hne
    have hn : ¬∀ z ∈ D, signs V z = b := by
      intro hv
      apply hne
      ext z
      by_cases hz : z ∈ D
      · have he := (hv z hz).trans (hb z hz).symm
        simpa [signs] using he
      · exact iff_of_false (fun hm => hz (mem_powerset.mp hV hm)) (fun hm => hz (hu hm))
    simp only [if_neg hn, mul_zero]

/-- The interval [l,l+N) in integer coordinates. -/
def sites (l : ℤ) (N : ℕ) : Finset ℤ :=
  univ.image fun i : Fin N => l + i.val

theorem mem_sites : x ∈ sites l N ↔ l ≤ x ∧ x < l + N := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    omega
  · intro h
    refine mem_image.mpr ⟨⟨(x - l).toNat, by omega⟩, mem_univ _, ?_⟩
    change l + ((x - l).toNat : ℤ) = x
    omega

private theorem sites_injective (l : ℤ) (N : ℕ) :
    Function.Injective (fun i : Fin N => l + (i.val : ℤ)) := by
  intro i j he
  apply Fin.ext
  exact_mod_cast add_left_cancel he

@[simp] theorem sites_card (l : ℤ) (N : ℕ) : (sites l N).card = N := by
  rw [sites, card_image_of_injective _ (sites_injective l N), card_univ, Fintype.card_fin]

def maskSites (T : Finset ℤ) (l : ℤ) (N : ℕ) : Finset ℤ :=
  T.biUnion fun t => sites (l + t) N

@[simp] theorem maskSites_zero (l : ℤ) (N : ℕ) : maskSites {0} l N = sites l N := by
  simp [maskSites]

theorem mem_maskSites {t : ℤ} (hx : x ∈ sites l N) (ht : t ∈ T) :
    x + t ∈ maskSites T l N := by
  obtain ⟨hl, hu⟩ := mem_sites.mp hx
  exact mem_biUnion.mpr ⟨t, ht, mem_sites.mpr ⟨by omega, by omega⟩⟩

theorem maskSites_card (T : Finset ℤ) (l : ℤ) (N : ℕ) :
    (maskSites T l N).card ≤ T.card * N :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => (sites_card _ _).le

/-- The masked maximum is a function of at most |T|N signs. -/
theorem maskMax_depends (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) :
    DependsOn (maskSites T l N) (fun w => (maskMax T l N b w : ℝ)) := by
  have mono : ∀ w v : Signs, (∀ z ∈ maskSites T l N, w z = v z) →
      maskMax T l N b w ≤ maskMax T l N b v := by
    intro w v he
    apply idealMax_mono le_rfl le_rfl
    intro z hl hu hw t ht
    exact (he _ (mem_maskSites (mem_sites.mpr ⟨hl, hu⟩) ht)).symm.trans (hw t ht)
  intro w v he
  exact congrArg Nat.cast (le_antisymm (mono w v he) (mono v w fun z hz => (he z hz).symm))

/-- Conditional expectation over precisely the signs that can enter a mask. -/
def maskMean (P : Profile) (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) : ℝ :=
  siteMean P (maskSites T l N) (fun w => (maskMax T l N b w : ℝ))

theorem maskMean_enlarge (P : Profile) (b : Bool) (h : maskSites T l N ⊆ D) :
    siteMean P D (fun w => (maskMax T l N b w : ℝ)) = maskMean P T l N b :=
  (maskMax_depends T l N b).enlarge P h

/-- Reindex sign assignments on [0,N) by ordinary length-N words. -/
theorem siteMean_word (P : Profile) (N : ℕ) (f : Signs → ℝ) :
    siteMean P (sites 0 N) f = wordMean P (fun w : Word N => f (read w)) := by
  let toWord := fun (U : Finset ℤ) (i : Fin N) => signs U i.val
  let toSet := fun w : Word N => (sites 0 N).filter fun z => read w z = true
  have hr (U : Finset ℤ) (hU : U ⊆ sites 0 N) : read (toWord U) = signs U := by
    funext z
    by_cases hz : 0 ≤ z ∧ z < N
    · simp [read, hz, toWord, Int.toNat_of_nonneg hz.1]
    · have hn : z ∉ U := fun hm => hz (by simpa using mem_sites.mp (hU hm))
      simp [read, hz, signs, hn]
  have hw (U : Finset ℤ) : siteMass P (sites 0 N) U = wordWeight P (toWord U) := by
    rw [siteMass, sites, prod_image (sites_injective 0 N).injOn]
    simp only [zero_add, wordWeight, toWord]
  apply sum_nbij' toWord toSet (fun _ _ => mem_univ _) (fun _ _ =>
    mem_powerset.mpr (filter_subset _ _))
  · intro U hU
    have h := mem_powerset.mp hU
    ext z
    simp only [toSet, hr U h, mem_filter, signs, decide_eq_true_eq]
    exact ⟨And.right, fun hz => ⟨h hz, hz⟩⟩
  · intro w _
    funext i
    have hm : (i.val : ℤ) ∈ sites 0 N := mem_sites.mpr ⟨by omega, by omega⟩
    simp [toWord, toSet, signs, hm, read_nat w i.val i.isLt]
  · intro U hU
    simp only [hw U, hr U (mem_powerset.mp hU)]

theorem maskMean_zero (P : Profile) (N : ℕ) (b : Bool) :
    maskMean P {0} 0 N b = wordMean P (fun w : Word N => (wordMax b w : ℝ)) := by
  rw [maskMean, maskSites_zero, siteMean_word]
  rfl

/-- Probability that every translate needed by an individual rank
has the target color. There is no assumption on the other ranks. -/
theorem masked_probability (P : Profile) (T : Finset ℤ) (b : Bool) (hx : x ∈ sites l N) :
    siteMean P (maskSites T l N) (fun w => if masked T b w x then 1 else 0) =
      ∏ t ∈ T, colorProb b (P (x + t)) := by
  let D := T.image (fun t => x + t)
  have hd : D ⊆ maskSites T l N := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    exact mem_maskSites hx ht
  have he (w : Signs) : masked T b w x ↔ ∀ z ∈ D, w z = b := by
    simp only [D, masked, forall_mem_image]
  simp_rw [he]
  rw [siteMean_cylinder P hd]
  exact prod_image (fun _ _ _ _ h => add_left_cancel h)

private theorem maskMax_le_hits (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (w : Signs) :
    (maskMax T l N b w : ℝ) ≤ (2 : ℝ) ^ (N - 1) *
      ∑ x ∈ sites l N, if masked T b w x then 1 else 0 := by
  let f := fun z => if masked T b w z then (1 : ℝ) else 0
  have hf : ∀ z ∈ sites l N, 0 ≤ f z := by
    intro z _
    unfold f
    split <;> norm_num
  rcases Nat.eq_zero_or_pos (maskMax T l N b w) with h | h
  · rw [h, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (by norm_num) _) (sum_nonneg hf)
  · obtain ⟨C, hc, _⟩ := idealMax_attained (l := l) (N := N) (A := masked T b w) h
    obtain ⟨hl, hu, hw⟩ := hc ∅ WeightedPoset.empty_ideal
    have hz : C.rank ∅ ∈ sites l N := mem_sites.mpr ⟨hl, hu⟩
    have hhit : 1 ≤ ∑ z ∈ sites l N, f z := by
      simpa only [f, if_pos hw] using single_le_sum hf hz
    refine le_trans ?_ (le_mul_of_one_le_right (pow_nonneg (by norm_num) _) hhit)
    unfold maskMax
    exact_mod_cast idealMax_bound l N (masked T b w)

/-- The bounded-length base case of the mask induction. This uses no
progression or window hypothesis on the pilot. -/
theorem maskMean_base {θ : Params} (h : ∀ z, θ.p ≤ P z ∧ P z ≤ 1 - θ.p)
    (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) :
    maskMean P T l N b ≤ (2 : ℝ) ^ (N - 1) * (N * (1 - θ.p) ^ T.card) := by
  have hu : ∀ z, 0 ≤ P z ∧ P z ≤ 1 := fun z =>
    ⟨θ.p_pos.le.trans (h z).1, (h z).2.trans (sub_le_self _ θ.p_pos.le)⟩
  have hh := siteMean_mono (f := fun w => (maskMax T l N b w : ℝ))
    (g := fun w => (2 : ℝ) ^ (N - 1) * ∑ z ∈ sites l N, if masked T b w z then 1 else 0)
    hu (maskSites T l N) (maskMax_le_hits T l N b)
  rw [siteMean_const_mul, siteMean_sum] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  calc
    _ ≤ ∑ _z ∈ sites l N, (1 - θ.p) ^ T.card := by
      apply sum_le_sum
      intro z hz
      rw [masked_probability P T b hz, ← prod_const]
      apply prod_le_prod
      · intro t _
        cases b
        · exact sub_nonneg.mpr (hu _).2
        · exact (hu _).1
      · intro t _
        cases b
        · exact sub_le_sub_left (h _).1 _
        · exact (h _).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, sites_card]

/-- A finite target for the conditional mask proof. All tested
translates lie in the common sign experiment on [0,n]. Each original
shift contributes its own interval weight, obtained by translating
a single observable G with a uniform mean bound. -/
def MaskTransferAt (ε A : ℝ) (θ : Params) : Prop :=
  ∃ K B r : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 < r ∧ r < 1 ∧
    ∀ n : ℕ, ∃ R ≥ n, ∀ (X : Pilot) (b : Bool),
      X.Stationary → InRange θ X → Tests ε A θ R b X →
      ∃ G : Profile → ℝ, X.expect G ≤ B ∧
        ∀ ω ∈ X.support, ∀ (T : Finset ℤ) (l : ℤ) (N : ℕ),
          0 ∈ T → 0 < N → maskSites T l N ⊆ sites 0 (n + 1) →
          maskMean (X.profile ω) T l N b ≤
            K * r ^ T.card * ∑ a ∈ T, intervalWeight G (l + a) N (X.profile ω)

theorem MaskTransferAt.transfer {ε A : ℝ} {θ : Params} (h : MaskTransferAt ε A θ) :
    TransferAt ε A θ := by
  obtain ⟨K, B, r, hk, hb, hr, _, hm⟩ := h
  apply WeightedTransferAt.transfer
  refine ⟨K * r, B, mul_nonneg hk hr.le, hb, ?_⟩
  intro n
  obtain ⟨R, hR, he⟩ := hm n
  refine ⟨R, hR, ?_⟩
  intro X b hs hv ht
  obtain ⟨G, hg, hw⟩ := he X b hs hv ht
  refine ⟨G, hg, ?_⟩
  intro ω hω
  simpa only [maskMean_zero, card_singleton, pow_one, sum_singleton, add_zero] using
    hw ω hω {0} 0 (n + 1) (mem_singleton_self _) (Nat.succ_pos _) (by simp)

def MaskTransfer : Prop :=
  ∃ ε₀ A₀ : ℝ, 0 < ε₀ ∧ ∀ ε A : ℝ, 0 < ε → ε < ε₀ → A₀ < A →
    ∀ θ : Params, MaskTransferAt ε A θ

theorem MaskTransfer.transfer (h : MaskTransfer) : Transfer := by
  obtain ⟨ε₀, A₀, he, h⟩ := h
  exact ⟨ε₀, A₀, he, fun ε A hp he ha θ => (h ε A hp he ha θ).transfer⟩

theorem order_of_masks (h : MaskTransfer) (he : Experiments) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      n ≤ 2 * Erdos1183.f n ∧ Erdos1183.f n ≤ (2 * C) * n :=
  order_of_experiments h.transfer he

#print axioms DependsOn.enlarge
#print axioms siteMean_cylinder
#print axioms maskMean_zero
#print axioms masked_probability
#print axioms maskMean_base
#print axioms MaskTransferAt.transfer
#print axioms order_of_masks

end PilotTransfer
