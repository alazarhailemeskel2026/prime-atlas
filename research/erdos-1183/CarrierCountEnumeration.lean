import CarrierCountCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Counting supports on an arbitrary carrier

This file proves the finite support count from Section 4 with an explicit
bound. We use fixed-size lists with repetitions as descriptions of
nonempty sets. Zero-only factors pad the length of sums. Nothing about
the description needs to be unique.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset
open scoped Pointwise Classical
noncomputable section

variable {D T : Finset ℕ} {H X m : ℕ}

/-- Possible sets of entries after h draws with replacement. -/
def picks (D : Finset ℕ) : ℕ → Finset (Finset ℕ) :=
  Nat.rec (motive := fun _ => Finset (Finset ℕ)) {∅}
    (fun _ S => D.biUnion fun v => S.image (insert v))

theorem picks_zero (D : Finset ℕ) : picks D 0 = {∅} := rfl

theorem picks_succ (D : Finset ℕ) (h : ℕ) :
    picks D (h+1) = D.biUnion fun v => (picks D h).image (insert v) := rfl

theorem picks_card (D : Finset ℕ) (h : ℕ) : (picks D h).card ≤ D.card ^ h := by
  induction h with
  | zero => simp [picks_zero]
  | succ h ih =>
    rw [picks_succ, pow_succ']
    exact card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans ih

theorem mem_picks (hTD : T ⊆ D) (hT : T.card ≤ H) (hp : H = 0 ∨ T.Nonempty) :
    T ∈ picks D H := by
  induction H generalizing T with
  | zero =>
    have he : T = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    simp [picks_zero,he]
  | succ H ih =>
    obtain ⟨v,hv⟩ := hp.resolve_left (by omega)
    rw [picks_succ]
    refine mem_biUnion.mpr ⟨v,hTD hv,mem_image.mpr ?_⟩
    by_cases hs : T.card ≤ H
    · exact ⟨T,ih hTD hs (.inr ⟨v,hv⟩),insert_eq_of_mem hv⟩
    · have hc := card_erase_of_mem hv
      refine ⟨T.erase v,ih ((erase_subset v T).trans hTD) (by omega) ?_,insert_erase hv⟩
      by_cases hh : H = 0
      · exact .inl hh
      · exact .inr (card_pos.mp (by omega))

/-- All sums of k supports with entries taken from D in H slots per factor. -/
def sums (D : Finset ℕ) (H : ℕ) : ℕ → Finset (Finset ℕ) :=
  Nat.rec (motive := fun _ => Finset (Finset ℕ)) {0}
    (fun _ S => (picks D H).biUnion fun E => S.image (E + ·))

theorem sums_zero (D : Finset ℕ) (H : ℕ) : sums D H 0 = {0} := rfl

theorem sums_succ (D : Finset ℕ) (H k : ℕ) :
    sums D H (k+1) = (picks D H).biUnion fun E => (sums D H k).image (E + ·) := rfl

theorem sums_card (D : Finset ℕ) (H k : ℕ) :
    (sums D H k).card ≤ (D.card ^ H) ^ k := by
  induction k with
  | zero => simp [sums_zero]
  | succ k ih =>
    rw [sums_succ, pow_succ']
    exact le_trans (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans ih)
      (Nat.mul_le_mul_right _ (picks_card _ _))

variable {ι : Type*} {I : Finset ι} {E : ι → Finset ℕ}

theorem mem_sums (hd : 0 ∈ D) (hH : 0 < H) (hI : I.card ≤ X)
    (hE : ∀ i ∈ I, E i ⊆ D ∧ (E i).card ≤ H ∧ 0 ∈ E i) :
    (∑ i ∈ I, E i) ∈ sums D H X := by
  classical
  induction X generalizing I with
  | zero =>
    have he : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hI)
    simp [he,sums_zero]
  | succ X ih =>
    rw [sums_succ, mem_biUnion]
    rcases I.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · have hd0 : (0 : Finset ℕ) ∈ picks D H :=
        mem_picks (zero_subset.mpr hd) (by simpa using hH) (.inr ⟨0,zero_mem_zero⟩)
      exact ⟨0,hd0,mem_image.mpr ⟨_,ih (I := I) (by simp [he]) hE,zero_add _⟩⟩
    · have hrest : (I.erase i).card ≤ X := by rw [card_erase_of_mem hi]; omega
      have hm := ih hrest fun j hj => hE j (mem_erase.mp hj).2
      obtain ⟨hD,hsize,hz⟩ := hE i hi
      exact ⟨E i,mem_picks hD hsize (.inr ⟨0,hz⟩),
        mem_image.mpr ⟨_,hm,add_sum_erase I E hi⟩⟩

/-- A membership witness for a translated support. Singleton factors and
the empty index set are allowed to simplify restriction to subfamilies. -/
def ShortSum (X H : ℕ) (U : Finset ℤ) : Prop :=
  ∃ (ι : Type) (I : Finset ι) (E : ι → Finset ℕ) (u : ℤ),
    I.card ≤ X ∧ (∀ i ∈ I, 0 ∈ E i ∧ (E i).card ≤ H) ∧
    U = translate u (∑ i ∈ I, E i)

/-- All size m translated supports with at most X factors of size at most H. -/
def family (A : Finset ℤ) (X H m : ℕ) : Finset (Finset ℤ) :=
  A.powerset.filter fun U => U.card = m ∧ ShortSum X H U

variable {A U : Finset ℤ}

theorem mem_family : U ∈ family A X H m ↔ U ⊆ A ∧ U.card = m ∧ ShortSum X H U := by
  rw [family,mem_filter,mem_powerset]

/-- The first part of the description uses only entries of the carrier.
The remaining factors use differences of the selected subsum. -/
private def book (A : Finset ℤ) (X H m : ℕ) : Finset (Finset ℤ) :=
  A.biUnion fun u =>
    ((sums (entries A) H (Nat.log 2 m)).filter fun T => T.card ≤ m).biUnion fun T =>
      (sums (offsets T) H X).image fun S => translate u (S + T)

private theorem subset_book (hH : 0 < H) : family A X H m ⊆ book A X H m := by
  rintro U hU
  obtain ⟨hA,hm,ι,I,E,u,hI,hE,rfl⟩ := mem_family.mp hU
  rw [translate_card] at hm
  have h0 : ∀ i ∈ I, 0 ∈ E i := fun i hi => (hE i hi).1
  obtain ⟨hu,he⟩ := contains_entries (zero_sum h0) hA
  obtain ⟨J,hJ,hlog,hoff⟩ := reduce h0
  rw [hm] at hlog
  let T := ∑ j ∈ J, E j
  have hT : T.card ≤ m := (card_le_card (subset_sum h0 hJ)).trans hm.le
  have he0 : 0 ∈ entries A := he (zero_sum h0)
  have hT0 : 0 ∈ T := zero_sum (fun i hi => h0 i (hJ hi))
  have ho0 : 0 ∈ offsets T := mem_image.mpr ⟨(0,0), mem_product.mpr ⟨hT0,hT0⟩, rfl⟩
  have hbook : T ∈ sums (entries A) H (Nat.log 2 m) := by
    apply mem_sums he0 hH hlog
    intro i hi
    have hiI := hJ hi
    exact ⟨(factor_subset_sum h0 hiI).trans he, (hE i hiI).2, h0 i hiI⟩
  have hrem : (∑ i ∈ I \ J, E i) ∈ sums (offsets T) H X := by
    apply mem_sums ho0 hH ((card_le_card sdiff_subset).trans hI)
    intro i hi
    obtain ⟨hiI,hiJ⟩ := mem_sdiff.mp hi
    exact ⟨hoff i hiI hiJ,(hE i hiI).2,h0 i hiI⟩
  exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hbook,hT⟩,
    mem_image.mpr ⟨_,hrem,congrArg (translate u) (sum_sdiff hJ)⟩⟩⟩

/-- Exact two-stage bound on the number of translated supports. -/
theorem family_card (A : Finset ℤ) (X m : ℕ) (hH : 0 < H) :
    (family A X H m).card ≤
      A.card * (((A.card ^ 2) ^ H) ^ Nat.log 2 m * ((m ^ 2) ^ H) ^ X) := by
  refine (card_le_card (subset_book hH)).trans ?_
  unfold book
  apply card_biUnion_le_card_mul
  intro u hu
  have h₁ : ((sums (entries A) H (Nat.log 2 m)).filter fun T => T.card ≤ m).card ≤
      ((A.card ^ 2) ^ H) ^ Nat.log 2 m :=
    (card_filter_le _ _).trans ((sums_card _ _ _).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (entries_card _) _) _))
  refine le_trans ?_ (Nat.mul_le_mul_right _ h₁)
  apply card_biUnion_le_card_mul
  intro T hT
  have h₂ : (offsets T).card ≤ m ^ 2 :=
    (offsets_card T).trans (Nat.pow_le_pow_left (mem_filter.mp hT).2 _)
  exact card_image_le.trans ((sums_card _ _ _).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left h₂ _) _))


/-- The base m+1 absorbs the shift and allows a smooth estimate at m = 1. -/
theorem family_card_pow (hA : A.card ≤ 2 ^ X) (hH : 0 < H) (hm : 0 < m) :
    (family A X H m).card ≤ (m+1) ^ (5 * X * H) := by
  have hd := Nat.pow_log_le_self 2 (Nat.ne_of_gt hm)
  have he : ((A.card ^ 2) ^ H) ^ Nat.log 2 m ≤ (m+1) ^ (2*X*H) := by
    calc
      _ ≤ (((2 ^ X) ^ 2) ^ H) ^ Nat.log 2 m :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hA _) _) _
      _ = (2 ^ (Nat.log 2 m)) ^ (2*X*H) := by
        simp only [← pow_mul]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_left (hd.trans (Nat.le_succ m)) _
  have hf : ((m ^ 2) ^ H) ^ X ≤ (m+1) ^ (2*X*H) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm H X, ← Nat.mul_assoc]
    exact Nat.pow_le_pow_left (Nat.le_succ m) _
  have hg : A.card ≤ (m+1) ^ (X*H) := by
    refine hA.trans ((Nat.pow_le_pow_left (show 2 ≤ m+1 by omega) X).trans ?_)
    exact Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right X hH)
  apply (family_card A X m hH).trans
  refine (Nat.mul_le_mul hg (Nat.mul_le_mul he hf)).trans ?_
  rw [← pow_add, ← pow_add]
  exact le_of_eq (congrArg ((m+1) ^ ·) (by ring))

end
end CarrierCount

#print axioms CarrierCount.family_card_pow
