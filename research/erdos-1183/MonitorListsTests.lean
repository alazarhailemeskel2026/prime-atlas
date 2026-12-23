import MonitorListsSelect
import MonitorListsFamily
import MonitorListsCollect

/-!
# Individual tests and their incidence costs

The cap A/p for a record of prior mass p is legal since p ≤ 1.
The rows do not carry an extra choice of anchor. The through-site
mass controls the sum of their reciprocal caps at that site.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists
namespace Family

variable {α V β : Type} (P : Family α V β)
variable {c A : ℝ} (hc : -1 < c ∧ c < 1)

def single (A : ℝ) (w : α) : Test V where
  sites := P.sites w
  cap := max 1 (A / P.p w)
  initial := le_max_left _ _
  c := c
  bounds := hc

def ordinary (A : ℝ) := live (P.R.image (P.single hc A))

theorem single_cap (hA : 1 ≤ A) {w : α} (hw : w ∈ P.R) :
    (P.single hc A w).cap = A / P.p w :=
  max_eq_right ((one_le_div (P.pos w hw)).mpr ((P.mass_le hw).trans hA))

theorem single_fee (hA : 1 ≤ A) {w : α} (hw : w ∈ P.R) :
    fee (P.single hc A w) = P.p w / A := by
  rw [fee,P.single_cap hc hA hw,one_div,inv_div]

theorem single_member {r : Test V} (h : r ∈ P.ordinary hc A) :
    ∃ w ∈ P.R, r.sites = P.sites w := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (live_iff.mp h).1
  exact ⟨w,hw,rfl⟩

theorem single_four (A : ℝ) (B : Finset V) :
    ((P.ordinary hc A).filter fun r => B ⊆ r.sites).card ≤
      (P.R.filter fun w => B ⊆ P.sites w).card := by
  apply le_trans _ (card_image_le (f := P.single hc A))
  apply card_le_card
  intro r hr
  obtain ⟨hr,hB⟩ := mem_filter.mp hr
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (live_iff.mp hr).1
  exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hB⟩,rfl⟩

theorem ordinary_cost (hA : 1 ≤ A) (v : V) :
    (∑ r ∈ P.ordinary hc A with v ∈ r.sites, 1 / r.cap) ≤ 1 / A := by
  have sub : (P.ordinary hc A).filter (fun r => v ∈ r.sites) ⊆
      (P.through v).image (P.single hc A) := by
    intro r hr
    obtain ⟨hr,hv⟩ := mem_filter.mp hr
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (live_iff.mp hr).1
    exact mem_image.mpr ⟨w,P.through_iff.mpr ⟨hw,P.sub w hw hv⟩,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => fee_nonneg r)).trans ?_
  refine (cost_image fee fee_nonneg).trans ?_
  rw [sum_congr rfl (fun w hw => P.single_fee hc hA (P.mem hw))]
  have ha : 0 < A := zero_lt_one.trans_le hA
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (P.total v) (by positivity)

def product (c : ℝ) (z : V → Option Bool) (b : Bool) (w : α) :=
  ∏ u ∈ P.sites w, factor c b (z u)

theorem passed_ordinary (hA : 1 ≤ A) {z : V → Option Bool}
    (hp : PassAll (P.ordinary hc A) z) (b : Bool) (w : α) (hw : w ∈ P.R) :
    P.p w * P.product c z b w ≤ A := by
  have h := pass_live.mp hp _ (mem_image_of_mem _ hw) b
  rw [P.single_cap hc hA hw, le_div_iff₀ (P.pos w hw), mul_comm] at h
  exact h

theorem product_pos {c : ℝ} (h : -1 < c ∧ c < 1) (z : V → Option Bool) (b : Bool) (w : α) :
    0 < P.product c z b w := prod_pos (fun u _ => (factor_bounds h b (z u)).1)

#print axioms ordinary_cost
#print axioms passed_ordinary
end Family
end MonitorLists
/-!
# Separated tests through a common anchor

First make a finite collection of tests for every anchor and
threshold. The selected lists only use high thresholds. The resulting
caps are legal and their prices add across all levels. Each incident
test traces back to a record containing both the site and the anchor.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists.Family
variable {α V β : Type} (P : Family α V β)
variable {t : ℕ} {A H c : ℝ} (hc : -1 < c ∧ c < 1)

/-- All choices are made before sampling the current signs. -/
abbrev Plans (t : ℕ) (A H : ℝ) := ∀ v, (P.data v).Selection t A H

theorem plans (ht : 0 < t) (hA : 1 ≤ A) (hH : 16 ≤ H)
    (hl : ((t + (t*P.m)^4 * P.lim : ℕ) : ℝ)*A ≤ H/2) :
    Nonempty (P.Plans t A H) :=
  ⟨fun v => Classical.choice ((P.data v).selection ht (by linarith : 0 ≤ A)
    (by linarith : 0 < H) hl)⟩

def sheet (t : ℕ) (v : V) (j : ℕ) (l : List α) : Test V where
  sites := P.listSites v l
  cap := max 1 ((2^j / 16)^t)
  initial := le_max_left _ _
  c := c
  bounds := hc

variable (W : P.Plans t A H)

theorem sheet_cap (hH : 16 ≤ H) {v : V} {j : ℕ} (hj : j < P.m)
    {l : List α} (hl : l ∈ (W v).S j) :
    (P.sheet hc t v j l).cap = ((2:ℝ)^j / 16)^t := by
  have hh := (W v).high j hj l hl
  exact max_eq_right (one_le_pow₀ ((one_le_div (by norm_num : (0:ℝ) < 16)).mpr (hH.trans hh.le)))

def sheetAt (v : V) : Finset (Test V) :=
  (range P.m).biUnion fun j => ((W v).S j).image (P.sheet hc t v j)

theorem sheetAt_iff {v : V} {r : Test V} :
    r ∈ P.sheetAt hc W v ↔ ∃ j < P.m, ∃ l ∈ (W v).S j, P.sheet hc t v j l = r := by
  simp [sheetAt]

theorem at_cost (hH : 16 ≤ H) (v : V) :
    (∑ r ∈ P.sheetAt hc W v, fee r) ≤
      P.m * (2 * ((P.through v).card + 1 : ℝ) * (32/H)^t) := by
  unfold sheetAt
  refine (cost_union fee fee_nonneg).trans (le_trans ?_ (W v).cost)
  refine sum_le_sum fun j hj => (cost_image fee fee_nonneg).trans ?_
  have eq (l : List α) (hl : l ∈ (W v).S j) :
      fee (P.sheet hc t v j l) = 1 / ((2:ℝ)^j / 16)^t := by
    rw [fee,P.sheet_cap hc W hH (mem_range.mp hj) hl]
  rw [sum_congr rfl eq]
  simp [System.price,div_eq_mul_inv]

variable [Fintype V]

def sheets := live (univ.biUnion (P.sheetAt hc W))

theorem sheet_member {r : Test V} (hr : r ∈ P.sheets hc W) :
    ∃ v l, valid (P.data v).step l ∧ l.length = t ∧ r.sites = P.listSites v l := by
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (live_iff.mp hr).1
  obtain ⟨j,hj,l,hl,rfl⟩ := (P.sheetAt_iff hc W).mp hv
  exact ⟨v,l,((W v).good j hj l hl).1,((W v).good j hj l hl).2,rfl⟩

theorem sheets_union (u : V) :
    (P.sheets hc W).filter (fun r => u ∈ r.sites) ⊆
      ((P.through u).biUnion P.anchor).biUnion (P.sheetAt hc W) := by
  intro r hr
  obtain ⟨hr,hu⟩ := mem_filter.mp hr
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (live_iff.mp hr).1
  refine mem_biUnion.mpr ⟨v,?_,hv⟩
  obtain ⟨j,hj,l,hl,rfl⟩ := (P.sheetAt_iff hc W).mp hv
  exact P.list_anchor ((W v).good j hj l hl).1 hu

theorem sheets_cost (hH : 16 ≤ H) {N : ℝ} (hn : 0 ≤ N)
    (hN : ∀ v : V, ((P.through v).card : ℝ) ≤ N) (u : V) :
    (∑ r ∈ P.sheets hc W with u ∈ r.sites, 1/r.cap) ≤
      P.m * N * (P.m * (2 * (N+1) * (32/H)^t)) := by
  let X := (P.through u).biUnion P.anchor
  have hX : (X.card : ℝ) ≤ P.m * N := by
    have h := card_biUnion_le_card_mul (P.through u) P.anchor P.m
      (fun w hw => P.size w (P.mem hw))
    rw [mul_comm] at h
    exact (show (X.card : ℝ) ≤ (P.m:ℝ) * (P.through u).card by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (hN u) (by positivity))
  have hh : 0 < H := by linarith
  refine (sum_le_sum_of_subset_of_nonneg (P.sheets_union hc W u)
    (fun r _ _ => fee_nonneg r)).trans ?_
  refine (cost_union fee fee_nonneg).trans ?_
  have hb (v : V) (_ : v ∈ X) : (∑ r ∈ P.sheetAt hc W v, fee r) ≤
      P.m * (2 * (N+1) * (32/H)^t) := by
    refine (P.at_cost hc W hH v).trans ?_
    gcongr
    exact hN v
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hX (by positivity)

theorem passed_sheets (hA : 1 ≤ A) (hH : 16 ≤ H) {z : V → Option Bool}
    (ho : PassAll (P.ordinary hc A) z) (hs : PassAll (P.sheets hc W) z)
    (b : Bool) (v : V) :
    (∑ w ∈ P.through v, P.p w * P.product c z b w) ≤ 1 + P.m * H := by
  let f := fun u => factor c b (z u)
  have hf : (P.data v).Factors (f ∘ P.point v) :=
    ⟨fun _ _ _ _ => (factor_bounds hc b _).1.le,
     fun _ _ _ _ => (factor_bounds hc b _).2.le⟩
  have he (w : α) (hw : w ∈ (P.data v).U) :
      (P.data v).p w * (P.data v).value (f ∘ P.point v) w =
        P.p w * P.product c z b w := by
    rw [P.value_eq v f (P.mem hw)]
    rfl
  apply le_trans (le_of_eq (sum_congr rfl he).symm)
  apply (W v).serve _ hf
  · intro w hw
    rw [he w hw]
    exact P.passed_ordinary hc hA ho b w (P.mem hw)
  intro j hj l hl
  have hm : P.sheet hc t v j l ∈ univ.biUnion (P.sheetAt hc W) :=
    mem_biUnion.mpr ⟨v,mem_univ _,(P.sheetAt_iff hc W).mpr ⟨j,hj,l,hl,rfl⟩⟩
  have hp := pass_live.mp hs _ hm b
  rw [P.sheet_cap hc W hH hj hl] at hp
  change (∏ u ∈ ((P.data v).row l).image (P.point v), f u) ≤ _ at hp
  rw [prod_image (P.point_inj v l)] at hp
  exact hp

#print axioms sheets_cost
#print axioms passed_sheets
end MonitorLists.Family
