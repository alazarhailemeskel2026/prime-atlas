import StageChainCosts

/-!
# A finite contraction for the probability of a deferred site

The induction keeps the same event E throughout. Weight each assignment
in E by the product on a chosen direct support R. Before reaching K sites,
the earliest deferral in the deterministic enlargement supplies the next
active row. A local row increases the size of R, allowing induction, and
an external row is estimated immediately. Bounds for the two total costs
are measured at every site and multiplied by the size of the enlargement.

This argument sums every potential choice, so no independence of the row
selection from raw signs is required. It pays an extra factor a per new
site and yields the discount a^(1-K) at the starting singleton.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns

variable {V I β : Type} [LinearOrder V] [Fintype V] [DecidableEq I]
  {P : Stage V I ℝ} {t : Plan V} {D : I → Plan V} {L : Finset I}
  {A E : Finset (Config V)} {q : V → β} {τ a : ℝ}
  {K B : ℕ} {v : V}

def localPrice (P : Stage V I ℝ) (D : I → Plan V) (a : ℝ) (i : I) :=
  bill a (P.row i) (D i)

def externalPrice (P : Stage V I ℝ) (D : I → Plan V) (q : V → β)
    (τ a : ℝ) (K : ℕ) (i : I) :=
  lastBill a K q τ (P.row i) (D i)

structure Fees (P : Stage V I ℝ) (D : I → Plan V) (L : Finset I)
    (q : V → β) (τ a : ℝ) (K B : ℕ) : Prop where
  pos : 0 < K
  one : 1 ≤ a
  listed : ∀ i ∈ L, i ∈ P.priority
  size : ∀ i ∈ L, (supp P i).card ≤ B
  step : ∀ R : Finset V, R.card ≤ K →
    (∑ i ∈ steps (supp P) L R, localPrice P D a i) +
      (∑ i ∈ touch (supp P) (external P L) (enlarge (supp P) L R),
        externalPrice P D q τ a K i) ≤ 1

theorem fees_of_incidence (hK : 0 < K) (ha : 1 ≤ a)
    (hL : ∀ i ∈ L, i ∈ P.priority) (hB : ∀ i ∈ L, (supp P i).card ≤ B)
    {d : ℕ} (hd : Four (supp P) L d) {u w : ℝ} (hn : 0 ≤ u + w)
    (hl : ∀ v, ∑ i ∈ L with v ∈ supp P i, localPrice P D a i ≤ u)
    (he : ∀ v, ∑ i ∈ external P L with v ∈ supp P i, externalPrice P D q τ a K i ≤ w)
    (hcost : volume K B d * (u + w) ≤ 1) :
    Fees P D L q τ a K B := by
  refine ⟨hK,ha,hL,hB,?_⟩
  intro R hr
  exact both_charges (supp P) L (external P L) (localPrice P D a) (externalPrice P D q τ a K)
    (fun _ _ => bill_nonneg ha _ _) (fun _ _ => lastBill_nonneg ha _ _ _ _ _) hd hB hl he
    hn hcost hr

theorem weighted_growth (H : Intro P t D) (M : Moments A (P.keep t) q τ)
    (F : Fees P D L q τ a K B) (hs : ∀ x ∈ A, Safe P D L x)
    (hv : v ∈ t.sites) (hE : E ⊆ A) (he : ∀ x ∈ E, P.keep t v x = false)
    (R : Finset V) (hr : v ∈ R) (hb : R.card ≤ K + B)
    (f : V → ℝ) (hf : Bounded f) :
    (∑ x ∈ E, gain (P.keep t) f R x * a^K) ≤ a^R.card * base A τ K B := by
  let g := P.keep t
  let C := base A τ K B
  let act := fun i => Active (P.row i) (D i) g
  let p := localPrice P D a
  let e := externalPrice P D q τ a K
  have hc : 0 ≤ C := base_nonneg A τ K B
  have ha0 := zero_le_one.trans F.one
  have all : ∀ j : ℕ, ∀ R : Finset V, K - R.card ≤ j → v ∈ R → R.card ≤ K + B →
      ∀ f : V → ℝ, Bounded f →
        (∑ x ∈ E, gain g f R x * a^K) ≤ a^R.card * C := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro U hj hu hn b hbb
      rcases le_or_gt K U.card with hk|hk
      · exact M.stop hE F.one hk hn hbb
      let W := enlarge (supp P) L U
      let L' := steps (supp P) L U
      let J := touch (supp P) (external P L) W
      let G := fun x => gain g b U x * a^K
      let T := a^U.card * C
      have hG (x : Config V) (_ : x ∈ E) : 0 ≤ G x :=
        mul_nonneg (hbb.positive g U x) (pow_nonneg ha0 _)
      have hchoose (x : Config V) (hx : x ∈ E) :
          (∃ i ∈ L', act i x) ∨ ∃ i ∈ J, act i x :=
        H.choose (hs x (hE hx)) hv (he x hx) hu
      have local_bound (i : I) (hi : i ∈ L') :
          ∑ x ∈ part E (act i), G x ≤ p i * T := by
        obtain ⟨hiL,hc3,hlt⟩ := step_mem (supp P) L hi
        have hd := inside_nodup (H.inside i (F.listed i hiL)) H.sorted.nodup
        apply local_step F.one hd hc3 hbb hc
        have hb' : (U ∪ supp P i).card ≤ K + B :=
          (card_union_le _ _).trans (Nat.add_le_add hk.le (F.size i hiL))
        have hj' : K - (U ∪ supp P i).card < j := by omega
        exact ih _ hj' _ le_rfl (mem_union_left _ hu) hb'
      have external_bound (i : I) (hi : i ∈ J) :
          ∑ x ∈ part E (act i), G x ≤ e i * T := by
        have hm := ((touch_spec _ _).mp hi).1
        have hip := List.mem_toFinset.mp (mem_sdiff.mp hm).1
        have hd := inside_nodup (H.inside i hip) H.sorted.nodup
        exact M.external_step hE F.one hd (P.row i) hk.le hbb B
      calc
        _ ≤ (∑ i ∈ L', ∑ x ∈ part E (act i), G x) +
            (∑ i ∈ J, ∑ x ∈ part E (act i), G x) :=
          sum_cover_two E L' J act act hchoose G hG
        _ ≤ (∑ i ∈ L', p i * T) + (∑ i ∈ J, e i * T) :=
          add_le_add (sum_le_sum local_bound) (sum_le_sum external_bound)
        _ ≤ T := by
          rw [← sum_mul,← sum_mul,← add_mul]
          exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg ha0 _) hc) (F.step U hk.le)
  exact all _ R le_rfl hr hb f hf

/-- Count conditioned assignments deferring one fixed site. -/
def dropped (P : Stage V I ℝ) (t : Plan V) (A : Finset (Config V)) (v : V) :=
  A.filter fun x => P.keep t v x = false

theorem defer_count (H : Intro P t D) (M : Moments A (P.keep t) q τ)
    (F : Fees P D L q τ a K B) (hs : ∀ x ∈ A, Safe P D L x)
    (hv : v ∈ t.sites) :
    ((dropped P t A v).card : ℝ) * a^K ≤
      a * (Real.exp (2 * τ * ((K+B : ℕ):ℝ)) * A.card) := by
  let E := dropped P t A v
  have hE : E ⊆ A := filter_subset _ _
  have hx : ∀ x ∈ E, P.keep t v x = false := fun _ h => (mem_filter.mp h).2
  have hk := F.pos
  have hB : ({v} : Finset V).card ≤ K+B := by rw [card_singleton]; omega
  have b : Bounded (fun _ : V => 0) := fun _ => by norm_num
  have h := weighted_growth H M F hs hv hE hx {v} (mem_singleton_self _) hB _ b
  simpa [E,gain,base] using h

theorem stage_bound (H : Intro P t D) (M : Moments A (P.keep t) q τ)
    (F : Fees P D L q τ a K B) (hs : ∀ x ∈ A, Safe P D L x)
    (hv : v ∈ t.sites) {p : ℝ} (hp : a * Real.exp (2 * τ * ((K+B : ℕ):ℝ)) ≤ p * a^K) :
    ((A.filter fun x => P.keep t v x = false).card : ℝ) ≤ p * A.card := by
  have h := defer_count H M F hs hv
  rw [← mul_assoc] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  rw [mul_right_comm p] at h'
  exact le_of_mul_le_mul_right h' (pow_pos (zero_lt_one.trans_le F.one) _)

#print axioms fees_of_incidence
#print axioms weighted_growth
#print axioms defer_count
#print axioms stage_bound

end StageChain
