import LocalDeletionMarkers

/-!
# Uniform finite hypotheses for initial stages

An upper row asks for few markers above the bottom stage. A supply class
consists of records with disjoint sets of letters after removing a common
anchor. They share a required stage and a lower bound on the mean, but
their lengths can differ. The output of each estimate is an explicit cover
and an incidence budget proportional to the individual proposal rate.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker

/-- One distinct-letter word or light row. -/
structure Upper (L : Type) where
  row : Finset L
  β : ℝ
  h : ℕ
  R : ℝ
  y : ℝ

/-- One class after separating off-anchor letters. -/
structure Supply (L J : Type) where
  I : Type
  [finite : Fintype I]
  row : I → Finset L
  stage : J
  δ : ℝ
  p : ℝ
  R : ℝ
  K : ℝ
  μ₀ : ℝ
  h : I → ℕ
  t : ℕ
  D : ℝ
  y : ℝ

attribute [instance] Supply.finite

variable {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [LinearOrder J] [OrderBot J]

namespace Upper

variable (A : Upper L) (T : Trial (L × J))

/-- Numerical form of the positive-marker test. With h = floor(βu)+1,
the two threshold inequalities hold. The bound on R applies separately
at each letter. -/
structure Valid : Prop where
  pos : 0 < A.R
  tail : ∀ u ∈ A.row, (∑ v ∈ higher u ⊥, T.r v) ≤ A.R
  cut : 0 < A.h
  lo : A.row.card * A.β ≤ A.h
  hi : (A.h:ℝ) ≤ A.row.card * A.β + 1
  rate : 0 ≤ A.y
  tiny : (Real.exp (2 * T.τ) * A.R) * Real.exp (A.y + 1) ≤ A.β

def mass : ℝ := Real.exp (-(A.row.card * (A.β * A.y)))

def price : ℝ := A.mass / A.R

def family (J : Type) [Fintype J] [LinearOrder J] [OrderBot J] :
    Family (L × J) := excess A.row J A.h

/-- Requirement on the final marker assignment. -/
def Good (m : L → J) : Prop :=
  (Family.count (fun u : ↥A.row => ⊥ < m u.val) : ℝ) ≤ A.row.card * A.β

variable {A T}

theorem Valid.cover (h : A.Valid T) :
    (A.family J).Covers T (pool A.row) (fun x => ¬ A.Good (initial x))
      A.mass (fun v => T.r v / A.R) := by
  have hd (v) : 0 ≤ T.r v / A.R := div_nonneg (T.valid v).1 h.pos.le
  have hr (v) : T.r v ≤ T.r v / A.R * A.R := (div_mul_cancel₀ _ h.pos.ne').symm.le
  have hb := positive_tail (mul_nonneg (Real.exp_pos _).le h.pos.le) h.rate h.lo h.tiny
  apply (excess_cover h.cut h.tail hd hr).enlarge (fun _ hh => hh) _ hb hd
  intro x hx
  by_contra hn
  have hlt : (active A.row x : ℝ) + 1 ≤ A.h := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hn)
  apply hx
  change (active A.row x : ℝ) ≤ _
  linarith [h.hi]

theorem Valid.load (h : A.Valid T) (v : L × J) :
    (A.family J).load T v ≤ T.r v * (if v.1 ∈ A.row then A.price else 0) := by
  by_cases hv : v.1 ∈ A.row
  · rw [if_pos hv]
    refine (h.cover.site v).trans_eq ?_
    rw [price]
    ring
  · rw [if_neg hv, mul_zero, h.cover.outside (v := v) hv]

end Upper

namespace Supply

variable (G : Supply L J) (T : Trial (L × J))

def mean (a : G.I) : ℝ := (G.row a).card * G.p

/-- The estimates underlying the simultaneous exclusion argument.
The row sets have already had the common anchor removed. -/
structure Valid : Prop where
  nonempty : ∀ a, (G.row a).Nonempty
  separate : ∀ a b u, u ∈ G.row a → u ∈ G.row b → a = b
  mean_min : ∀ a, G.μ₀ ≤ G.mean a
  level : ∀ a, G.δ ≤ G.mean a / 4
  fixed : ∀ a, ∀ u ∈ G.row a, T.r (u,G.stage) = G.p
  tail : ∀ a, ∀ u ∈ G.row a, (∑ v ∈ higher u G.stage, T.r v) ≤ G.R
  small : Real.exp (4 * T.τ) * G.R * Real.exp 2 ≤ 1 / 4
  ratio : 0 ≤ G.K
  at_base : 1 ≤ G.K * G.p
  at_tail : 1 ≤ G.K * G.R
  cut : ∀ a, 0 < G.h a
  lo : ∀ a, G.mean a / 4 ≤ G.h a
  hi : ∀ a, (G.h a : ℝ) < G.mean a / 4 + 1
  t_pos : 0 < G.t
  amount : (Fintype.card G.I : ℝ) ≤ G.t * Real.exp G.D
  gap : G.D + G.y + 2 ≤ G.μ₀ / 9

def mass : ℝ := Real.exp (-(G.t * G.y))

def price : ℝ := G.K * G.mass

def family : Family (L × J) :=
  Family.select (fun a => witnesses (G.row a) G.stage (G.mean a) (G.h a)) G.t

/-- Restricted support pool, after excluding the anchor. -/
def uses (u : L) : Prop := ∃ a, u ∈ G.row a

/-- Number of deficient records at the prescribed threshold. -/
def poor (m : L → J) : ℕ :=
  Family.count (fun a : G.I =>
    (Family.count (fun u : ↥(G.row a) => m u.val = G.stage) : ℝ) < G.δ)

def Good (m : L → J) : Prop := G.poor m < G.t

variable {G T}

theorem Valid.record (h : G.Valid T) (a : G.I) :
    (witnesses (G.row a) G.stage (G.mean a) (G.h a)).Covers T (pool (G.row a))
      (fun x => (atStage (G.row a) G.stage x : ℝ) < G.δ)
      (2 * Real.exp (-G.μ₀ / 9)) (fun v => G.K * T.r v) := by
  have hd (v) : 0 ≤ G.K * T.r v := mul_nonneg h.ratio (T.valid v).1
  have h1 : ∀ u ∈ G.row a, 1 ≤ G.K * T.r (u,G.stage) := by
    intro u hu
    rw [h.fixed a u hu]
    exact h.at_base
  have hr : ∀ u ∈ G.row a, ∀ v ∈ higher u G.stage, T.r v ≤ G.K * T.r v * G.R := by
    intro _ _ v _
    rw [mul_comm G.K, mul_assoc]
    exact le_mul_of_one_le_right (T.valid v).1 h.at_tail
  have hf := witness_cover (T := T) (d := fun v => G.K * T.r v) (μ := G.mean a)
    (h.nonempty a) (h.fixed a) h1 (h.tail a) hd hr
    rfl (h.level a) (h.cut a) (h.lo a) (h.hi a) h.small
  refine hf.enlarge (fun _ hh => hh) (fun _ hh => hh) ?_ hd
  exact mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith [h.mean_min a]))
    (by norm_num)

theorem Valid.cover (h : G.Valid T) :
    G.family.Covers T (fun v => G.uses v.1) (fun x => ¬ G.Good (initial x))
      G.mass (fun v => G.K * T.r v) := by
  have hu : Family.Separate (fun a => pool (J := J) (G.row a)) :=
    fun a b v ha hb => h.separate a b v.1 ha hb
  have hd (v) : 0 ≤ G.K * T.r v := mul_nonneg h.ratio (T.valid v).1
  have hf := Family.covers_select h.t_pos h.record hu hd
  exact hf.enlarge (fun _ hh => hh) (fun _ hx => le_of_not_gt hx)
    (deficient_tail h.amount h.gap) hd

theorem Valid.load (h : G.Valid T) (v : L × J) :
    G.family.load T v ≤ T.r v * (if G.uses v.1 then G.price else 0) := by
  by_cases hv : G.uses v.1
  · rw [if_pos hv]
    refine (h.cover.site v).trans_eq ?_
    rw [price]
    ring
  · rw [if_neg hv, mul_zero, h.cover.outside (v := v) hv]

end Supply
end Marker
end LocalDeletion
end

/-!
# A common assignment of initial stages

The two incidence hypotheses below bound explicit finite sums over rows
or supply classes through each letter. They have no dependence on the
chosen proposal. The individual rate of that proposal is restored by
the witness estimates. Combining the two event families then gives the
marker charge hypothesis and hence an assignment good for every row
and every class.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker

variable {L J U H : Type} [Fintype L] [DecidableEq L] [Fintype J] [LinearOrder J] [OrderBot J]
  [Fintype U] [Fintype H]

/-- Joint assignment for finitely many positive-marker caps and supply
classes. The second budget represents off-anchor incidences only. -/
theorem assignment (T : Trial (L × J)) (A : U → Upper L) (G : H → Supply L J)
    (ha : ∀ i, (A i).Valid T) (hg : ∀ i, (G i).Valid T)
    (hupper : ∀ u, (∑ i with u ∈ (A i).row, (A i).price) ≤ T.τ / 2)
    (hsupply : ∀ u, (∑ i with (G i).uses u, (G i).price) ≤ T.τ / 2) :
    ∃ m : L → J, (∀ i, (A i).Good m) ∧ ∀ i, (G i).Good m := by
  let D := Family.choose fun i => (A i).family J
  let E := Family.choose fun i => (G i).family
  have hn : ∀ j, ((D.add E).event j).support.Nonempty := by
    rintro (i|i)
    · exact (ha i.1).cover.nonempty i.2
    · exact (hg i.1).cover.nonempty i.2
  have hs (v : L × J) : (D.add E).load T v ≤ T.τ * T.r v := by
    rw [Family.load_add]
    have h1 : D.load T v ≤ T.r v * (T.τ / 2) := by
      unfold D
      rw [Family.load_choose]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hupper v.1) (T.valid v).1)
      rw [sum_filter, mul_sum]
      exact sum_le_sum fun i _ => (ha i).load v
    have h2 : E.load T v ≤ T.r v * (T.τ / 2) := by
      unfold E
      rw [Family.load_choose]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsupply v.1) (T.valid v).1)
      rw [sum_filter, mul_sum]
      exact sum_le_sum fun i _ => (hg i).load v
    linarith
  obtain ⟨x,hx⟩ := (D.add E).avoid_all T hn hs
  refine ⟨initial x, ?_, ?_⟩
  · intro i
    by_contra h
    obtain ⟨j,hj⟩ := (ha i).cover.detects x h
    exact hx (Sum.inl ⟨i,j⟩) hj
  · intro i
    by_contra h
    obtain ⟨j,hj⟩ := (hg i).cover.detects x h
    exact hx (Sum.inr ⟨i,j⟩) hj

omit [Fintype L] [DecidableEq L] [Fintype J] [LinearOrder J] [OrderBot J] in
/-- Convert strict thresholds for the color classes at one anchor into
the required total. For instance take a = ceil(2^(m^.25)) and
b = 2^(-2m^.997). The second ceiling costs nothing after strictness. -/
theorem aggregate (G : H → Supply L J) (m : L → J) (hg : ∀ i, (G i).Good m)
    {a b : ℝ}
    (ht : ∀ i, ((G i).t : ℝ) ≤ a + Fintype.card (G i).I * b + 1) :
    (∑ i, ((G i).poor m : ℝ)) ≤
      Fintype.card H * a + (∑ i, (Fintype.card (G i).I : ℝ)) * b := by
  calc
    _ ≤ ∑ i, (a + Fintype.card (G i).I * b) := by
      apply sum_le_sum
      intro i _
      have hp : ((G i).poor m : ℝ) + 1 ≤ (G i).t := by
        exact_mod_cast Nat.succ_le_of_lt (show (G i).poor m < (G i).t from hg i)
      linarith [ht i]
    _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_mul]

#print axioms assignment
#print axioms aggregate

end Marker
end LocalDeletion
end

/-!
# Row and color partitions for the initial markers

At most M repetitions of any letter suffice to partition all positions
into M distinct-letter rows whose sizes differ by at most one. Here a
minimum sum of squared sizes gives the balance directly. For a collection
of records, a separate greedy coloring splits them into classes with
disjoint off-anchor letters.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Partition

variable {I L : Type} [Fintype I] [DecidableEq I] {M : ℕ}

/-- A graph of degree strictly less than M has a proper M-coloring. -/
theorem greedy (hM : 0 < M) (edge : I → I → Prop) [DecidableRel edge]
    (symm : ∀ i j, edge i j → edge j i)
    (deg : ∀ i, (univ.filter fun j => j ≠ i ∧ edge i j).card < M) :
    ∃ f : I → Fin M, ∀ i j, i ≠ j → edge i j → f i ≠ f j := by
  suffices hp : ∀ A : Finset I, ∃ f : I → Fin M,
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → edge i j → f i ≠ f j by
    obtain ⟨f,hf⟩ := hp univ
    exact ⟨f,fun i j => hf i (mem_univ i) j (mem_univ j)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hM⟩, fun _ h => False.elim (notMem_empty _ h)⟩
  | @insert i A hi ih =>
    obtain ⟨f,hf⟩ := ih
    let D := A.filter (edge i)
    have hs : D ⊆ univ.filter (fun j => j ≠ i ∧ edge i j) := by
      intro j hj
      obtain ⟨ha,he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _, fun h => hi (h ▸ ha), he⟩
    have hc : (D.image f).card < (univ : Finset (Fin M)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (card_image_le.trans (card_le_card hs)) (deg i)
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hc
    have hfresh (j) (hj : j ∈ A) (he : edge i j) : k ≠ f j :=
      fun h => hk (by rw [h]; exact mem_image_of_mem f (mem_filter.mpr ⟨hj,he⟩))
    refine ⟨fun j => if j = i then k else f j, ?_⟩
    intro j hjall l hlall hne he
    dsimp only
    rcases mem_insert.mp hjall with rfl|hj
    · have hl' := (mem_insert.mp hlall).resolve_left hne.symm
      rw [if_pos rfl, if_neg hne.symm]
      exact hfresh l hl' he
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [if_neg hji]
      rcases mem_insert.mp hlall with rfl|hl
      · rw [if_pos rfl]
        exact (hfresh j hj (symm _ _ he)).symm
      · have hli : l ≠ i := fun h => hi (h ▸ hl)
        rw [if_neg hli]
        exact hf j hj l hl hne he

/-- Color the graph of intersecting records. The degree can be bounded by
summing, over letters of a record, the number of other records using it. -/
theorem separate [DecidableEq L] (hM : 0 < M) (A : I → Finset L)
    (h : ∀ i, (∑ v ∈ A i, (univ.filter fun j => j ≠ i ∧ v ∈ A j).card) < M) :
    ∃ f : I → Fin M, ∀ i j, i ≠ j → f i = f j → Disjoint (A i) (A j) := by
  let edge := fun i j => ¬ Disjoint (A i) (A j)
  have hs (i j) : edge i j → edge j i := fun hn hd => hn hd.symm
  have hd (i) : (univ.filter fun j => j ≠ i ∧ edge i j).card < M := by
    refine lt_of_le_of_lt ?_ (h i)
    let D := fun v => univ.filter fun j => j ≠ i ∧ v ∈ A j
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := A i) (t := D))
    intro j hj
    obtain ⟨_,hne,he⟩ := mem_filter.mp hj
    obtain ⟨v,hv,hw⟩ := Finset.not_disjoint_iff.mp he
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hne,hw⟩⟩
  obtain ⟨f,hf⟩ := greedy hM edge hs hd
  exact ⟨f,fun i j hne he => by by_contra hbad; exact hf i j hne hbad he⟩

/-- Row membership and the distinct-letter condition. -/
def row (f : I → Fin M) (k : Fin M) : Finset I := univ.filter fun i => f i = k

omit [DecidableEq I] in
theorem mem_row {f : I → Fin M} {k : Fin M} {i : I} :
    i ∈ row f k ↔ f i = k := by simp [row]

def Proper (v : I → L) (f : I → Fin M) : Prop :=
  ∀ i j, v i = v j → f i = f j → i = j

theorem proper_exists [DecidableEq L] (v : I → L) (hM : 0 < M)
    (h : ∀ u, (univ.filter fun i => v i = u).card ≤ M) :
    ∃ f : I → Fin M, Proper v f := by
  have hd (i) : (univ.filter fun j => j ≠ i ∧ v i = v j).card < M := by
    apply lt_of_lt_of_le _ (h (v i))
    apply card_lt_card
    apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun hn => (mem_filter.mp hn).2.1 rfl⟩
    · exact fun _ hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2.symm⟩
  obtain ⟨f,hf⟩ := greedy hM (fun i j => v i = v j) (fun _ _ h => h.symm) hd
  exact ⟨f,fun i j he hc => by by_contra hne; exact hf i j hne he hc⟩

omit [DecidableEq I] in
/-- A large row contains a letter absent from a smaller row. -/
theorem fresh [DecidableEq L] {v : I → L} {f : I → Fin M} (hf : Proper v f)
    {k l : Fin M} (h : (row f k).card < (row f l).card) :
    ∃ i, f i = l ∧ ∀ j, f j = k → v i ≠ v j := by
  have hin : Set.InjOn v (row f l) := by
    intro i hi j hj he
    exact hf i j he ((mem_row.mp hi).trans (mem_row.mp hj).symm)
  have hc : ((row f k).image v).card < ((row f l).image v).card :=
    (lt_of_le_of_lt card_image_le h).trans_eq (card_image_of_injOn hin).symm
  obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact ⟨i,mem_row.mp hi,fun j hj he =>
    hb (by rw [he]; exact mem_image_of_mem v (mem_row.mpr hj))⟩

def energy (f : I → Fin M) : ℕ := ∑ k, (row f k).card ^ 2

/-- Move one position to a row missing its letter. -/
theorem swap {v : I → L} {f : I → Fin M} (hf : Proper v f) {k l : Fin M}
    (h : (row f k).card + 1 < (row f l).card) {i : I}
    (hi : f i = l) (hv : ∀ j, f j = k → v i ≠ v j) :
    ∃ g : I → Fin M, Proper v g ∧ energy g < energy f := by
  have hkl : k ≠ l := fun he => by rw [he] at h; omega
  let g := fun j => if j = i then k else f j
  have hg : Proper v g := by
    intro a b hab hrow
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · exact hb.symm
      · have hb' : f b = k := by simpa [g,hb] using hrow.symm
        exact False.elim (hv b hb' hab)
    · by_cases hb : b = i
      · subst b
        have ha' : f a = k := by simpa [g,ha] using hrow
        exact False.elim (hv a ha' hab.symm)
      · exact hf a b hab (by simpa [g,ha,hb] using hrow)
  refine ⟨g,hg,?_⟩
  have hk : (row g k).card = (row f k).card + 1 := by
    have he : row g k = insert i (row f k) := by
      ext j
      by_cases hj : j = i <;> simp [mem_row,hj,g]
    rw [he, card_insert_of_notMem (by simpa [mem_row, hi] using hkl.symm)]
  have hl : (row f l).card = (row g l).card + 1 := by
    have he : row f l = insert i (row g l) := by
      ext j
      by_cases hj : j = i <;> simp [mem_row,hj,g,hi]
    rw [he, card_insert_of_notMem (by simpa [mem_row,g] using hkl)]
  have ho : ∀ j ∈ (univ.erase k).erase l, row g j = row f j := by
    intro j hj
    simp only [mem_erase] at hj
    obtain ⟨hjl,hjk,_⟩ := hj
    ext a
    by_cases ha : a = i
    · simp [mem_row,ha,g,hi,hjk.symm,hjl.symm]
    · simp [mem_row,ha,g]
  have hsum : (∑ j ∈ (univ.erase k).erase l, (row g j).card ^ 2) =
      ∑ j ∈ (univ.erase k).erase l, (row f j).card ^ 2 :=
    sum_congr rfl fun j hj => by rw [ho j hj]
  have hl' : l ∈ univ.erase k := mem_erase.mpr ⟨hkl.symm,mem_univ _⟩
  unfold energy
  rw [← sum_erase_add _ _ (mem_univ k),← sum_erase_add _ _ hl',
      ← sum_erase_add _ (fun j => (row f j).card ^ 2) (mem_univ k),
      ← sum_erase_add _ (fun j => (row f j).card ^ 2) hl', hsum, hk, hl]
  rw [hl] at h
  nlinarith

/-- Distinct-letter rows, all with at least floor(n/M) sites. -/
theorem light_rows [DecidableEq L] (v : I → L) (hM : 0 < M)
    (h : ∀ u, (univ.filter fun i => v i = u).card ≤ M) :
    ∃ f : I → Fin M, Proper v f ∧
      (∀ k l, (row f l).card ≤ (row f k).card + 1) ∧
      ∀ k, Fintype.card I / M ≤ (row f k).card := by
  let P := univ.filter (Proper v : (I → Fin M) → Prop)
  have hn : P.Nonempty := by
    obtain ⟨f,hf⟩ := proper_exists v hM h
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,hf,hmin⟩ := P.exists_min_image energy hn
  have ok := (mem_filter.mp hf).2
  have hbal (k l : Fin M) : (row f l).card ≤ (row f k).card + 1 := by
    by_contra hbad
    have hh := lt_of_not_ge hbad
    obtain ⟨i,hi,hv⟩ := fresh ok (lt_trans (Nat.lt_succ_self _) hh)
    obtain ⟨g,hg,hg'⟩ := swap ok hh hi hv
    exact (hmin g (mem_filter.mpr ⟨mem_univ _,hg⟩)).not_gt hg'
  refine ⟨f,ok,hbal,fun k => ?_⟩
  have hsum : Fintype.card I = ∑ l, (row f l).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := f) (fun i _ => mem_univ _)
  have hlt : Fintype.card I < ((row f k).card + 1) * M := by
    calc
      _ = ∑ l, (row f l).card := hsum
      _ < ∑ _l : Fin M, ((row f k).card + 1) :=
        sum_lt_sum (fun l _ => hbal k l) ⟨k,mem_univ _,Nat.lt_succ_self _⟩
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM).mpr hlt)

/-- Each row in the selected segment contains at least floor(k/(4M))
positions if at least k/4 of the original positions are light. -/
theorem light_size [DecidableEq L] (v : I → L) (hM : 0 < M)
    {k : ℕ} (hk : k ≤ 4 * Fintype.card I)
    (h : ∀ u, (univ.filter fun i => v i = u).card ≤ M) :
    ∃ f : I → Fin M, Proper v f ∧ ∀ j, k / (4 * M) ≤ (row f j).card := by
  obtain ⟨f,ok,_,hr⟩ := light_rows v hM h
  refine ⟨f,ok,fun j => ?_⟩
  rw [← Nat.div_div_eq_div_mul]
  exact (Nat.div_le_div_right (show k / 4 ≤ Fintype.card I by omega)).trans (hr j)

#print axioms greedy
#print axioms separate
#print axioms light_rows
#print axioms light_size

end Partition
end LocalDeletion
end
