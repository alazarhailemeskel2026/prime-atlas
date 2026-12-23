import StageLawPrice
import WindowMomentSampling
import StageLawArray
import ForcedWordArrays
import WindowMomentBranches
import StageRawLate

/-!
# Potential classes determine the stage price

The ordered distinct-label test is against the whole requested set,
including inactive sites. At an early stage the coarse labels used
by the schedule agree whenever the relevant dyadic classes agree.
At every other stage it suffices to read a single site index. The
law then covers all draws, including draws with repeated starts.
-/

set_option autoImplicit false
open Finset WindowMoment StageRaw
open scoped Classical
noncomputable section
namespace StageLaw.Program

variable {V D Q B Y : Type} {x m M d k : ℕ} (P : Program V)
  (S : WindowMoment.Schedule D Q d k)

/-- The schedule may rename the labels, provided that equal test classes
give equal schedule labels. The condition concerns only the rectangle. -/
structure Compatible (p : ℝ → V → B) (M m x : ℕ) : Prop where
  priced : ∀ j ∈ P.stages, ∃ q : V → Q,
    Signing.Covers q (stageBlocks p (2^j)) (tau (2^j) M) (price M m j) ∧
    ∀ (i : Fin d) (l : Fin k) (i' : Fin d) (l' : Fin k),
      q (P.index j (x+i.val+l.val*d)) = q (P.index j (x+i'.val+l'.val*d)) →
        S.label j i l = S.label j i' l'

variable [LinearOrder V] {p : ℝ → V → B} {μ : Law (History ℕ V)} {r : P.Ready}

theorem stage_entries
    (h : P.Laws (fun j => stageBlocks p (2^j)) (fun j => tau (2^j) M))
    (hr : P.Runs r μ) (ν : Law Y) (hs : P.Compatible S p M m x)
    {c : ℝ} (h₀ : -1 < c ∧ c < 1) (b : Bool)
    (a : Draw (m^2) (Fin d)) (j : ℕ) (hj : j ∈ P.stages)
    (U : Finset (Fin (m^2) × Fin k)) (hu : U.card ≤ m^2*k)
    (hi : Set.InjOn (fun z : Fin (m^2) × Fin k => S.label j (a z.1) z.2) U) :
    (ForcedWord.joint μ ν).GivenLE (P.message j)
      (fun w => ∏ z ∈ U, P.entry c b j (x+(a z.1).val + z.2.val*d) w)
      (fun _ => Real.exp (loss M m k j)) := by
  let pos := fun z : Fin (m^2) × Fin k => x+(a z.1).val + z.2.val*d
  obtain ⟨q,hy,hq⟩ := hs.priced j hj
  refine h.entries hr ν hj h₀ b (price_nonneg M m j) hy pos hu ?_
  exact fun _ hz _ hz' he => hi hz hz' (hq _ _ _ _ he)

#print axioms stage_entries
end StageLaw.Program

end

/-!
# An observed exceptional event for a complete rectangle

The same fixed rectangle handles all d starts. For its complement
of failure the nonregular words in the main range satisfy the forced
word conditions. The locked-site bound and the associated full product
are valid on every admissible trace, whether or not a failure occurs.
-/

set_option autoImplicit false
open Finset WindowMoment PilotTransfer
open ForcedWord (AtScale Inside On Controlled joint window_inside)
open scoped Classical
noncomputable section

namespace StageLaw

def rectangle (x d k : ℕ) := (range (k*d)).image (fun n => x+n)

theorem on_rectangle {x d k : ℕ} (i : Fin d) :
    On (rectangle x d k) (x+i.val) d k := by
  intro j hj
  refine mem_image.mpr ⟨i.val + j*d,mem_range.mpr ?_, (Nat.add_assoc _ _ _).symm⟩
  calc
    _ < d+j*d := Nat.add_lt_add_right i.isLt _
    _ = (j+1)*d := by rw [Nat.succ_mul,Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hj

namespace Program
variable {V Y L : Type} (P : Program V)
  {a : ℝ} {K m d k x N : ℕ} {μ : Law (History ℕ V)} {r : P.Ready}
  {c : ForcedWord.Config} {w : History ℕ V × Y}

theorem test_stage (m : ℕ) :
    StageRaw.lateStage m = LocalDeletion.Marker.Data.target m := by
  rw [StageRaw.lateStage,LocalDeletion.Marker.Data.target]
  norm_num

theorem test_locks {j : ℕ} {w : History ℕ V} (he : P.Clear m (rectangle x d k) w)
    (ht : j = StageRaw.lateStage m) (hj : j ∈ P.stages) (i : Fin d) (l : Fin k)
    (ha : P.active j (before P.base j w) (x+i.val+l.val*d)) :
    P.decision j (before P.base j w) (P.index j (x+i.val+l.val*d)) (w j) = true := by
  have heq := ht.trans (test_stage m)
  have hn := on_rectangle (x := x) (k := k) i l.val l.isLt
  have hw : j ∈ watch m := by rw [heq]; exact mem_insert_self _ _
  cases hv : P.decision j (before P.base j w) (P.index j (x+i.val+l.val*d)) (w j) with
  | true => rfl
  | false => exact (he _ hn j hw ⟨hj,⟨ha,hv⟩,Or.inl heq⟩).elim

#print axioms test_locks

def survives (m x d k : ℕ) (w : History ℕ V × Y) := P.Clear m (rectangle x d k) w.1

def term {d k : ℕ} (coef : ℝ) (b : Bool) (x j : ℕ) (i : Fin d) (l : Fin k)
    (w : History ℕ V × Y) :=
  P.entry coef b j (x+i.val+l.val*d) w

theorem observed (μ : Law (History ℕ V)) (ν : Law Y) (m x d k : ℕ) :
    (joint μ ν).Observed Prod.fst (ind (P.survives m x d k)) :=
  joint_observed μ ν (ind (P.Clear m (rectangle x d k)))

theorem arrayTail {slow : ℕ → L} (h : P.Runs r μ) (b : P.Bounds a K)
    (hc : ∀ m ≥ c.start, Cut a (2*c.B+1) K m)
    (hr : ∀ w ∈ μ.support, ∀ n < N, P.Route w n)
    (hR : ∀ w ∈ μ.support, P.Records c N slow w) :
    ForcedWord.ArrayTail c N slow μ P.signs 1 := by
  intro m hm A hA hs
  refine le_trans ?_ (P.array h b (hc m hm) A (hs.trans (ForcedWord.array_size c m)))
  apply Law.mono
  intro w hw
  by_cases he : P.Clear m A w
  · have hg : ¬¬ForcedWord.GoodArray c slow (P.signs w) m A := by
      intro hn
      apply hn
      intro u v t hd hu ho hk ha
      exact P.good (hr w hw) (hR w hw) hm hA he hd hu ho hk ha
    unfold ind
    rw [if_neg hg,if_neg (not_not.mpr he)]
  · unfold ind
    rw [if_pos he]
    split <;> norm_num

#print axioms arrayTail

theorem tail (h : P.Runs r μ) (ν : Law Y) (b : P.Bounds a K)
    (hc : Cut a (2*c.B+1) K m) (hd : AtScale m d) (hk : k ≤ 2*c.h m) (x : ℕ) :
    (joint μ ν).prob (fun w => ¬P.survives m x d k w) ≤ ForcedWord.exception 1 m := by
  have hn : (rectangle x d k).card ≤ 2*c.h m * 2^m :=
    card_image_le.trans ((card_range _).le.trans (Nat.mul_le_mul hk hd.2))
  exact (joint_event μ ν (fun w => ¬P.Clear m (rectangle x d k) w)).trans_le
    (P.array h b hc _ (hn.trans (ForcedWord.array_size c m)))

theorem rest {regular : ℕ → ℕ → ℕ → ℕ → Prop} {slow : ℕ → L}
    (hr : ∀ n < N, P.Route w.1 n) (hR : P.Catalog c N slow regular w.1)
    (hm : c.start ≤ m) (hd : AtScale m d) (hf : x + windowSpan d k ≤ N)
    (ho : ∀ i < d, c.ordinary m (x+i) d k) (he : P.survives m x d k w)
    (hk : c.Main m k) (i : Fin d) (hi : ¬regular m (x+i.val) d k) :
    Controlled c slow (P.signs w.1) m (x+i.val) d k := by
  have hh := window_inside hf i.isLt
  exact P.controlled hr (hR hm hd hh (ho _ i.isLt) hk (Or.inr hi)) hh (on_rectangle i) he

theorem locked_terms {coef : ℝ} (hb : -1 < coef ∧ coef < 1) (b : Bool)
    (hf : x + windowSpan d k ≤ N) (hr : ∀ n < N, P.Route w.1 n) (i : Fin d) :
    Branch.Locked (fun l : Fin k => fun j => P.term coef b x j i l w) P.stages univ := by
  refine ⟨?_,?_,?_⟩
  · intro l _ j _
    exact (P.toSigning.entry_bounds hb b j _ w).1.le
  · intro l _ j _
    exact (P.toSigning.entry_bounds hb b j _ w).2.le
  · intro l _ j hj j' hj' hn
    have hs := hr _ (window_inside hf i.isLt l.val l.isLt)
    unfold term Signing.entry
    by_cases h : j = P.finish w.1 (x+i.val+l.val*d)
    · right
      rw [P.read_eq hs hj',if_neg (fun t => hn (h.trans t.symm))]
      rfl
    · left
      rw [P.read_eq hs hj,if_neg h]
      rfl

theorem mean_terms (coef : ℝ) (b : Bool)
    (hf : x + windowSpan d k ≤ N) (hr : ∀ n < N, P.Route w.1 n) (i : Fin d) (l : Fin k) :
    (∏ j ∈ P.stages, P.term coef b x j i l w) =
      MonitorLists.factor coef b (some (P.signs w.1 (x+i.val+l.val*d))) := by
  have hs := hr _ (window_inside hf i.isLt l.val l.isLt)
  have hh := P.finish_stage hs
  unfold term Signing.entry
  rw [prod_eq_single_of_mem _ hh]
  · rw [P.read_eq hs hh,if_pos rfl]
  · intro j hj hn
    rw [P.read_eq hs hj,if_neg hn]
    rfl

#print axioms observed
#print axioms tail
#print axioms rest
#print axioms locked_terms
#print axioms mean_terms
end Program
end StageLaw

end
