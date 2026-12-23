import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import MatrixLabelFuture

/-!
# A maximal square minor over a finite field

Section 11 uses matrix rank to freeze the unexposed entries of a random
matrix. Here a minor means a square block with trivial kernel. Extending
a minor by a column which it does not span gives a larger such block.
This also handles the empty minor and matrices of rank zero.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MatrixProb
variable {σ K : Type*} [Field K] {A B : σ → σ → K} {I J : Finset σ}

/-- Action of selected columns. -/
def act (A : σ → σ → K) (I : Finset σ) (x : σ → K) (r : σ) : K :=
  ∑ i ∈ I, A r i * x i

/-- I selects columns and J selects rows. -/
structure Minor (A : σ → σ → K) (I J : Finset σ) : Prop where
  card : I.card = J.card
  ker : ∀ x, (∀ r ∈ J, act A I x r = 0) → ∀ i ∈ I, x i = 0

def Complete (A : σ → σ → K) (I : Finset σ) : Prop :=
  ∀ c, ∃ x, ∀ r, act A I x r = A r c

theorem Minor.unique (h : Minor A I J) {x y : σ → K}
    (he : ∀ r ∈ J, act A I x r = act A I y r) : ∀ i ∈ I, x i = y i := by
  have hz : ∀ r ∈ J, act A I (fun i => x i - y i) r = 0 := by
    intro r hr
    rw [act]
    simp only [mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr (he r hr)
  intro i hi
  exact sub_eq_zero.mp (h.ker _ hz i hi)

theorem Minor.solve [Fintype K] (h : Minor A I J) (y : σ → K) :
    ∃ x, ∀ r ∈ J, act A I x r = y r := by
  let ext := fun (f : I → K) (i : σ) => if hi : i ∈ I then f ⟨i,hi⟩ else 0
  let test := fun (f : I → K) (r : J) => act A I (ext f) r.val
  have hinj : Function.Injective test := by
    intro f g e
    have eq : ∀ i ∈ I, ext f i = ext g i := h.unique (fun r hr => congrFun e ⟨r,hr⟩)
    exact funext fun i => by simpa [ext, i.property] using eq i.val i.property
  have hcard : Fintype.card (I → K) = Fintype.card (J → K) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,h.card]
  have hb := (Fintype.bijective_iff_injective_and_card test).mpr ⟨hinj,hcard⟩
  obtain ⟨f,hf⟩ := hb.2 (fun j => y j.val)
  exact ⟨ext f,fun r hr => congrFun hf ⟨r,hr⟩⟩

theorem Minor.extend (h : Minor A I J) {x : σ → K} {c r : σ}
    (hc : c ∉ I) (hfit : ∀ j ∈ J, act A I x j = A j c)
    (hr : act A I x r ≠ A r c) :
    Minor A (insert c I) (insert r J) := by
  have hnr : r ∉ J := fun h' => hr (hfit r h')
  refine ⟨by rw [card_insert_of_notMem hc,card_insert_of_notMem hnr,h.card],?_⟩
  intro z hz
  let w : σ → K := fun i => z i + x i * z c
  have he : ∀ j ∈ insert r J, A j c * z c + act A I z j = 0 := by
    intro j hj
    simpa only [act,sum_insert hc] using hz j hj
  have hw (j : σ) : act A I w j = act A I z j + act A I x j * z c := by
    simp only [act,w,mul_add,sum_add_distrib,sum_mul,mul_assoc]
  have h0 : ∀ j ∈ J, act A I w j = 0 := by
    intro j hj
    rw [hw, hfit j hj, add_comm]
    exact he j (mem_insert_of_mem hj)
  have h1 := h.ker w h0
  have h2 : act A I z r + act A I x r * z c = 0 := by
    rw [← hw]
    exact sum_eq_zero fun i hi => by rw [h1 i hi,mul_zero]
  have h3 : (act A I x r - A r c) * z c = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact add_left_cancel (h2.trans (by rw [add_comm]; exact (he r (mem_insert_self _ _)).symm))
  have hc0 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hr)
  intro i hi
  rcases mem_insert.mp hi with h | h
  · rwa [h]
  · simpa only [w,hc0,mul_zero,add_zero] using h1 i h

/-- A maximal minor spans every column. -/
theorem minor_complete [Fintype σ] [Fintype K] (A : σ → σ → K) :
    ∃ I J, Minor A I J ∧ Complete A I := by
  let C := (univ : Finset (Finset σ × Finset σ)).filter (fun p => Minor A p.1 p.2)
  have hn : C.Nonempty := ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,⟨rfl,by simp⟩⟩⟩
  obtain ⟨⟨I,J⟩,hm,hmax⟩ := C.exists_max_image (fun p => p.1.card) hn
  have hM : Minor A I J := (mem_filter.mp hm).2
  refine ⟨I,J,hM,?_⟩
  intro c
  by_cases hc : c ∈ I
  · refine ⟨fun i => if c = i then 1 else 0,fun r => ?_⟩
    simp [act,mul_ite,hc]
  obtain ⟨x,hfit⟩ := hM.solve (fun j => A j c)
  refine ⟨x,fun r => ?_⟩
  by_contra hr
  have he := hM.extend hc hfit hr
  have hc' : (insert c I,insert r J) ∈ C := mem_filter.mpr ⟨mem_univ _,he⟩
  have hle : (insert c I).card ≤ I.card := hmax _ hc'
  rw [card_insert_of_notMem hc] at hle
  exact (Nat.not_succ_le_self _) hle

/-- The entries in the selected rows or columns suffice to reconstruct
the entire matrix if the selected columns span the remaining ones. -/
theorem forced (hm : Minor A I J) (ha : Complete A I) (hb : Complete B I)
    (e : ∀ r c, c ∈ I ∨ r ∈ J → A r c = B r c) : A = B := by
  funext r c
  obtain ⟨x,hx⟩ := ha c
  obtain ⟨y,hy⟩ := hb c
  have hcy (j : σ) : act A I y j = B j c := by
    rw [← hy]
    apply sum_congr rfl
    intro i hi
    rw [e j i (.inl hi)]
  have eq := hm.unique (x := x) (y := y) (by
    intro j hj
    rw [hx, hcy, e j c (.inr hj)])
  rw [← hx r,← hcy r]
  apply sum_congr rfl
  intro i hi
  rw [eq i hi]

#print axioms minor_complete
#print axioms forced
end MatrixProb
end

/-!
# The low-rank count at one matrix index

For a fixed unrounded displacement, Y is the array of bin numbers at
resolution P. A scale is good if all matrices on its list admit a minor
of order at least half the side length, rounded down. The list has at
most 28 choices per entry. At a bad scale a maximal minor forces every
entry outside its rows and columns, including when the minor is empty.
Only P ≤ Q is needed for recovering bin numbers from their residues.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb
variable {σ : Type*}

def errors (P : ℕ) : Finset ℤ :=
  ((Icc (-3 : ℤ) 3) ×ˢ (Icc (-2 : ℤ) 1)).image (fun p => p.1 + P*p.2)

theorem errors_card (P : ℕ) : (errors P).card ≤ 28 := by
  unfold errors
  apply card_image_le.trans
  rw [card_product,Int.card_Icc,Int.card_Icc]
  decide

def bins (n : ℕ) (f : σ → ℤ) : Prop := ∀ i, 0 ≤ f i ∧ f i < n

def adj (Y δ : σ → σ → ℤ) (r i : σ) := Y r i + δ r i

def modMat (Q : ℕ) (A : σ → σ → ℤ) (r i : σ) : ZMod Q := (A r i : ZMod Q)

theorem bins_cast {Q n : ℕ} (hn : n ≤ Q) {x y : ℤ}
    (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n)
    (he : (x : ZMod Q) = (y : ZMod Q)) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff',Int.emod_eq_of_lt hx.1 (by omega),
    Int.emod_eq_of_lt hy.1 (by omega)] at he
  exact he

variable [Fintype σ]

def errList (P : ℕ) : Finset (σ → σ → ℤ) :=
  Fintype.piFinset (fun _ => Fintype.piFinset (fun _ => errors P))

theorem errList_card (P : ℕ) :
    (errList (σ := σ) P).card ≤ 28 ^ (Fintype.card σ ^ 2) := by
  simp only [errList, Fintype.card_piFinset, prod_const,card_univ]
  rw [← pow_mul,← sq]
  exact Nat.pow_le_pow_left (errors_card P) _

def exposed (I J : Finset σ) : Finset (σ × σ) :=
  univ \ ((univ \ J) ×ˢ (univ \ I))

theorem mem_exposed {I J : Finset σ} {r c : σ} :
    (r,c) ∈ exposed I J ↔ c ∈ I ∨ r ∈ J := by
  simp only [exposed,mem_sdiff,mem_univ,mem_product,true_and]
  tauto

theorem exposed_card {I J : Finset σ} (he : I.card = J.card)
    (hi : I.card < Fintype.card σ / 2) :
    (exposed I J).card ≤ Fintype.card σ ^ 2 - (Fintype.card σ / 2)^2 := by
  rw [exposed,card_sdiff_of_subset (subset_univ _),card_product,
    card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),
    card_univ,card_univ,Fintype.card_prod,← he,← sq,← sq]
  exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (by omega) 2) _

variable (S : Scale) [Fact S.Q.Prime]

def High (A : σ → σ → ℤ) : Prop :=
  ∃ I J, Minor (modMat S.Q A) I J ∧ Fintype.card σ / 2 ≤ I.card

def Good (Y : σ → σ → ℤ) : Prop :=
  ∀ δ ∈ errList S.P, High S (adj Y δ)

def Entry (Y : σ → σ → ℤ) : Prop := ∀ r, bins S.P (Y r)

omit [Fact S.Q.Prime] in
theorem p_le_q : S.P ≤ S.Q :=
  (Nat.le_mul_of_pos_right _ S.fpos).trans S.product

private def reveal (I J : Finset σ) (Y : σ → σ → ℤ) (p : exposed I J) : ℤ :=
  Y p.val.1 p.val.2

private theorem determine {δ Y Z : σ → σ → ℤ} {I J : Finset σ}
    (hy : Entry S Y) (hz : Entry S Z)
    (hm : Minor (modMat S.Q (adj Y δ)) I J)
    (hmY : Complete (modMat S.Q (adj Y δ)) I)
    (hmZ : Complete (modMat S.Q (adj Z δ)) I)
    (he : reveal I J Y = reveal I J Z) : Y = Z := by
  have hg : modMat S.Q (adj Y δ) = modMat S.Q (adj Z δ) := by
    apply forced hm hmY hmZ
    intro r c hr
    have hep : Y r c = Z r c := congrFun he ⟨(r,c),mem_exposed.mpr hr⟩
    simp only [modMat, adj, hep]
  funext r c
  have hh := congrFun (congrFun hg r) c
  simp only [modMat,adj,Int.cast_add,add_left_inj] at hh
  exact bins_cast (p_le_q S) (hy r c) (hz r c) hh

private theorem one_minor (δ : σ → σ → ℤ) (I J : Finset σ)
    {P : (σ → σ → ℤ) → Prop} (hp : ∀ Y, P Y → Entry S Y)
    (hm : ∀ Y, P Y → Minor (modMat S.Q (adj Y δ)) I J)
    (hc : ∀ Y, P Y → Complete (modMat S.Q (adj Y δ)) I)
    (hl : ∀ Y, P Y → ¬ High S (adj Y δ)) :
    Cost P id (S.P ^ (Fintype.card σ ^ 2 - (Fintype.card σ / 2)^2)) := by
  by_cases h : ∃ Y, P Y
  · obtain ⟨Y,hY⟩ := h
    have he := hm Y hY
    have hi : I.card < Fintype.card σ / 2 :=
      lt_of_not_ge (fun h' => hl Y hY ⟨I,J,he,h'⟩)
    have hb : Cost P (reveal I J) (S.P ^ Fintype.card (exposed I J)) :=
      Cost.power fun p => Cost.bounded (fun Z hZ => hp Z hZ p.val.1 p.val.2)
    refine (hb.determines (g := id) ?_).bound ?_
    · exact fun U hU V hV e =>
        determine S (hp _ hU) (hp _ hV) (hm _ hU) (hc _ hU) (hc _ hV) e
    · rw [Fintype.card_coe]
      exact Nat.pow_le_pow_right S.ppos (exposed_card he.card hi)
  exact ⟨∅,by simp,fun x hx => (h ⟨x,hx⟩).elim⟩

def loss (s : ℕ) := (s / 2) ^ 2

def choices (s : ℕ) := 28 ^ (s ^ 2) * (2^s * 2^s)

/-- This count is uniform over all ways of generating the bin arrays. -/
theorem bad_cost :
    Cost (fun Y : σ → σ → ℤ => Entry S Y ∧ ¬ Good S Y) id
      (choices (Fintype.card σ) * S.P ^ (Fintype.card σ ^ 2 - loss (Fintype.card σ))) := by
  let a := Fintype.card σ
  let m := S.P ^ (a ^ 2 - loss a)
  let C := (univ : Finset (Finset σ × Finset σ))
  have hb : (errList (σ := σ) S.P).card * (C.card * m) ≤ choices a * m := by
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    dsimp [C,choices,a]
    rw [Fintype.card_prod,Fintype.card_finset]
    exact Nat.mul_le_mul_right _ (errList_card S.P)
  refine Cost.bound ?_ hb
  refine Cost.alternatives (errList S.P)
    (fun δ Y => ¬ High S (adj Y δ)) ?_ ?_
  · intro Y hY
    have h := hY.2
    unfold Good at h
    push_neg at h
    exact h
  intro δ
  refine Cost.alternatives C (fun p Y => Minor (modMat S.Q (adj Y δ)) p.1 p.2 ∧
    Complete (modMat S.Q (adj Y δ)) p.1) ?_ ?_
  · intro Y _
    obtain ⟨I,J,H⟩ := minor_complete (modMat S.Q (adj Y δ))
    exact ⟨(I,J),mem_univ _,H⟩
  intro p
  exact one_minor S δ p.1 p.2 (fun _ h => h.1.1.1) (fun _ h => h.2.1)
    (fun _ h => h.2.2) (fun _ h => h.1.2)

#print axioms bad_cost
end MatrixProb
end

/-!
# Repetition at a good scale permits few x-values

At a prescribed displacement the matrix differences belong to a finite
list. For each good matrix a minor determines the exceptional coordinates
of x once the others and the projected row residues are known. Counting
integer representatives gives a bound in the form needed for multiplying
across scales, with no assumption of independence of x.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb
variable {σ : Type*}

def nearSet (S : Scale) : Finset ℤ :=
  let d : ℤ := (S.Q / S.F : ℕ)
  (Icc (-d) d).image (fun i => i % (S.Q : ℤ))

def width (S : Scale) : ℕ := 2 * (S.Q / S.F) + 1

theorem width_le (S : Scale) : width S * S.F ≤ 3 * S.Q := by
  have hm : S.Q / S.F * S.F ≤ S.Q := Nat.div_mul_le_self _ _
  have hf : S.F ≤ S.Q := (Nat.le_mul_of_pos_left _ S.ppos).trans S.product
  rw [width,add_mul,one_mul,mul_assoc]
  omega

theorem near_card (S : Scale) : (nearSet S).card ≤ width S := by
  unfold nearSet
  apply card_image_le.trans
  rw [Int.card_Icc, width]
  omega

variable [Fintype σ] (S : Scale)

def Hits (A : σ → σ → ℤ) (x : σ → ℤ) : Prop :=
  ∀ r, dot (A r) x % (S.Q : ℤ) ∈ nearSet S

def allowed (Y : σ → σ → ℤ) : Finset (σ → ℤ) :=
  (Fintype.piFinset (fun _ => Ico (0 : ℤ) S.Q)).filter
    (fun x => ∃ δ ∈ errList S.P, Hits S (adj Y δ) x)

theorem mem_allowed {Y : σ → σ → ℤ} {x : σ → ℤ} :
    x ∈ allowed S Y ↔ bins S.Q x ∧ ∃ δ ∈ errList S.P, Hits S (adj Y δ) x := by
  simp only [allowed,mem_filter,Fintype.mem_piFinset,mem_Ico,bins]

variable [Fact S.Q.Prime]

theorem act_total (A : σ → σ → ℤ) (x : σ → ℤ) (r : σ) :
    act (modMat S.Q A) univ (fun i => (x i : ZMod S.Q)) r =
    (dot (A r) x : ZMod S.Q) := by
  simp only [act,modMat,dot,Int.cast_sum,Int.cast_mul]

theorem recover {A : σ → σ → ℤ} {I J : Finset σ} {x y : σ → ℤ}
    (hm : Minor (modMat S.Q A) I J)
    (hx : bins S.Q x) (hy : bins S.Q y)
    (ho : ∀ i ∉ I, x i = y i)
    (he : ∀ r ∈ J, dot (A r) x % (S.Q : ℤ) = dot (A r) y % (S.Q : ℤ)) :
    x = y := by
  let g := modMat S.Q A
  let z := fun i => (x i : ZMod S.Q)
  let w := fun i => (y i : ZMod S.Q)
  have he' : ∀ r ∈ J, act g I z r = act g I w r := by
    intro r hr
    have ht : act g univ z r = act g univ w r := by
      rw [act_total,act_total,ZMod.intCast_eq_intCast_iff']
      exact he r hr
    have hc : ∀ u, act g (univ \ I) u r + act g I u r = act g univ u r :=
      fun u => sum_sdiff (subset_univ _)
    have hd : act g (univ \ I) z r = act g (univ \ I) w r := by
      apply sum_congr rfl
      intro i hi
      simp only [z,w,ho i (mem_sdiff.mp hi).2]
    rw [← hc z,← hc w,hd] at ht
    exact add_left_cancel ht
  funext i
  by_cases hi : i ∈ I
  · exact bins_cast le_rfl (hx i) (hy i) (hm.unique he' i hi)
  exact ho i hi

theorem minor_count {A : σ → σ → ℤ} {I J : Finset σ}
    (hm : Minor (modMat S.Q A) I J) :
    Cost (fun x => bins S.Q x ∧ Hits S A x) id
      (S.Q^(Fintype.card σ - I.card) * width S ^ I.card) := by
  let T := (univ \ I : Finset σ)
  let P := fun x => bins S.Q x ∧ Hits S A x
  have ht : Cost P (fun x (i : T) => x i.val) (S.Q ^ (Fintype.card σ - I.card)) := by
    have hc : Fintype.card σ - I.card = Fintype.card T := by
      rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ]
    rw [hc]
    exact Cost.power fun i => Cost.bounded (fun _ h => h.1 i.val)
  have hj : Cost P (fun x (j : J) => dot (A j.val) x % (S.Q : ℤ))
      (width S ^ I.card) := by
    rw [hm.card, ← Fintype.card_coe J]
    exact Cost.power fun j => ⟨nearSet S,near_card S,fun _ h => h.2 j.val⟩
  refine (ht.pair hj).determines (g := id) ?_
  intro x hx y hy e
  apply recover S hm hx.1 hy.1
  · intro i hi
    exact congrFun (congrArg Prod.fst e) ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  · exact fun r hr => congrFun (congrArg Prod.snd e) ⟨r,hr⟩

omit [Fact S.Q.Prime] in
private theorem compare {a s : ℕ} (hale : a ≤ s) (hha : s/2 ≤ a) :
    (S.Q ^ (s-a) * width S ^ a) * S.F ^ (s/2) ≤ 3^s * S.Q^s := by
  have hmul : S.F ^ (s/2) ≤ S.F ^ a := Nat.pow_le_pow_right S.fpos hha
  calc
    _ ≤ (S.Q ^ (s-a) * width S ^ a) * S.F ^ a := Nat.mul_le_mul_left _ hmul
    _ = S.Q ^ (s-a) * (width S * S.F)^a := by rw [mul_pow,mul_assoc]
    _ ≤ S.Q ^ (s-a) * (3 * S.Q)^a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_le S) _)
    _ = 3^a * S.Q^s := by
      rw [mul_pow,mul_left_comm,← pow_add,Nat.sub_add_cancel hale]
    _ ≤ 3^s * S.Q^s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hale)

def factor (s : ℕ) := 28 ^ (s^2) * 3^s

/-- Explicit allowance per good index in a full window. -/
theorem allowed_bound {Y : σ → σ → ℤ} (h : Good S Y) :
    (allowed S Y).card * S.F ^ (Fintype.card σ / 2) ≤
      factor (Fintype.card σ) * S.Q ^ Fintype.card σ := by
  let s := Fintype.card σ
  let U := errList (σ := σ) S.P
  let v (δ : σ → σ → ℤ) := (allowed S Y).filter (Hits S (adj Y δ))
  have hsub : allowed S Y ⊆ U.biUnion v := by
    intro x hx
    obtain ⟨δ,hδ,hx'⟩ := ((mem_allowed S).mp hx).2
    exact mem_biUnion.mpr ⟨δ,hδ,mem_filter.mpr ⟨hx,hx'⟩⟩
  have hcost : ∀ δ ∈ U, (v δ).card * S.F^(s/2) ≤ 3^s*S.Q^s := by
    intro δ hδ
    obtain ⟨I,J,hM,hk⟩ := h δ hδ
    have hb := (minor_count S hM).card_image (v δ) (by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact ⟨((mem_allowed S).mp ha).1,hb⟩)
    rw [image_id] at hb
    exact (Nat.mul_le_mul_right _ hb).trans (compare S (card_le_univ _) hk)
  calc
    _ ≤ (∑ δ ∈ U, (v δ).card) * S.F^(s/2) :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ δ ∈ U, (v δ).card * S.F^(s/2) := by rw [sum_mul]
    _ ≤ ∑ _δ ∈ U, 3^s * S.Q^s := sum_le_sum hcost
    _ = U.card * (3^s * S.Q^s) := by rw [sum_const,smul_eq_mul]
    _ ≤ 28^(s^2) * (3^s * S.Q^s) := Nat.mul_le_mul_right _ (errList_card S.P)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms recover
#print axioms allowed_bound
end MatrixProb
