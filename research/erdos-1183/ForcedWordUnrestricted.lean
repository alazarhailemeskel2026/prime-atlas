import ForcedWordScales
import ForcedWordThrough
import ForcedWordGrid
import GeoLabelSphereCap

/-!
# The unrestricted incidence bound for ordinary enlarged words
-/

set_option autoImplicit false
noncomputable section

section

/-!
## A single future change

Through length Bm the coarse quotient by 2^U takes at most two
values. The cut position splits the word into intervals on each
of which every future rounding is constant. Only one index can
have a nonconstant rounding. This allows encoding just one pair
of norm labels. For ordinary words this exceptional index lies
below the ordinary rounding threshold.
-/

open scoped Classical

namespace ForcedWord
namespace Future

variable {c : Config} {z : ℕ × ℕ} {m k l r i : ℕ}

def site (z : ℕ × ℕ) (i : ℕ) := z.1 + i*z.2

def lastSite (z : ℕ × ℕ) (k : ℕ) := site z (k-1)

def q (c : Config) (m : ℕ) (x : ℕ) := x / 2^c.U m

theorem site_le (z : ℕ × ℕ) {i j : ℕ} (h : i ≤ j) : site z i ≤ site z j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem first_le (z : ℕ × ℕ) (i : ℕ) : z.1 ≤ site z i := Nat.le_add_right _ _

theorem last_le (hd : AtScale m z.2) (hk : k ≤ c.h m) :
    lastSite z k ≤ z.1 + 2^c.U m :=
  Nat.add_le_add_left ((Nat.mul_le_mul_right _ (show k-1 ≤ 2*k by omega)).trans
    (c.span hd hk)) _

theorem coarse (hd : AtScale m z.2) (hk : k ≤ c.h m) (hl : c.U m ≤ l) :
    lastSite z k / 2^l ≤ z.1 / 2^l + 1 := by
  have he : lastSite z k ≤ z.1 + 2^l :=
    (last_le (z := z) hd hk).trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hl) _)
  exact (Nat.div_le_div_right he).trans_eq (Nat.add_div_right _ (by positivity))

def moved (c : Config) (m k : ℕ) (z : ℕ × ℕ) (i : ℕ) : Prop :=
  i < k ∧ q c m z.1 < q c m (site z i)

def cut (c : Config) (m k : ℕ) (z : ℕ × ℕ) :=
  if h : ∃ i, moved c m k z i then Nat.find h else k

theorem cut_le (c : Config) (m k : ℕ) (z : ℕ × ℕ) : cut c m k z ≤ k := by
  unfold cut
  split
  next h => exact (Nat.find_spec h).1.le
  next => exact le_rfl

theorem left (hi : i < cut c m k z) : q c m (site z i) = q c m z.1 := by
  have hj := hi.trans_le (cut_le c m k z)
  have hl : q c m z.1 ≤ q c m (site z i) := Nat.div_le_div_right (first_le z i)
  by_contra hn
  have ht : moved c m k z i := ⟨hj,lt_of_le_of_ne hl (Ne.symm hn)⟩
  have he : ∃ i, moved c m k z i := ⟨i,ht⟩
  unfold cut at hi
  rw [dif_pos he] at hi
  exact Nat.find_min he hi ht

theorem right (hd : AtScale m z.2) (hk : k ≤ c.h m) (hi : i < k)
    (h : cut c m k z ≤ i) : q c m (site z i) = q c m (lastSite z k) := by
  have hl : q c m (site z i) ≤ q c m (lastSite z k) :=
    Nat.div_le_div_right (site_le z (show i ≤ k-1 by omega))
  have hr : q c m (lastSite z k) ≤ q c m z.1 + 1 :=
    coarse (z := z) hd hk le_rfl
  unfold cut at h
  split at h
  next he =>
    have hq : q c m z.1 < q c m (site z i) :=
      (Nat.find_spec he).2.trans_le (Nat.div_le_div_right (site_le z h))
    omega
  next => omega

def changed (c : Config) (m k : ℕ) (z : ℕ × ℕ) (l : ℕ) : Prop :=
  c.U m ≤ l ∧ c.retained (l+1) ∧ cell l (lastSite z k) ≠ cell l z.1

theorem changed.le (hd : AtScale m z.2) (hk : k ≤ c.h m)
    (hl : changed c m k z l) (hr : changed c m k z r) : r ≤ l := by
  by_contra! h
  have hq := coarse (z := z) hd hk hl.1
  have he : z.1 / 2^l ≤ lastSite z k / 2^l :=
    Nat.div_le_div_right (first_le z (k-1))
  have hn := hl.2.2
  unfold cell at hn
  apply hr.2.2
  refine cell_eq (U := l+1) ?_ h
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

theorem changed.unique (hd : AtScale m z.2) (hk : k ≤ c.h m)
    (hl : changed c m k z l) (hr : changed c m k z r) : r = l :=
  le_antisymm (hl.le hd hk hr) (hr.le hd hk hl)

def index (c : Config) (m k : ℕ) (z : ℕ × ℕ) :=
  if h : ∃ l, changed c m k z l then h.choose else 0

theorem visible (hd : AtScale m z.2) (h : c.ordinary m z.1 z.2 k) :
    (index c m k z:ℝ)+1 ≤ (m:ℝ)^(1001/1000:ℝ) := by
  unfold index
  split
  next he =>
    have hc := he.choose_spec
    have hk : k ≠ 0 := by
      intro h
      apply hc.2.2
      simp [lastSite,site,h]
    by_contra! hlt
    exact hc.2.2 (h (k-1) (by omega) _ hc.2.1 hlt)
  next =>
    have hm : (1:ℝ) ≤ m := by exact_mod_cast hd.pos
    rw [Nat.cast_zero, zero_add]
    exact Real.one_le_rpow hm (by norm_num)

theorem stable (hd : AtScale m z.2) (hk : k ≤ c.h m) (hi : i < k)
    (hl : c.U m ≤ l) (hr : c.retained (l+1)) (hn : l ≠ index c m k z) :
    cell l (site z i) = cell l z.1 := by
  by_cases h : i < cut c m k z
  · exact cell_eq (left h) hl
  rw [cell_eq (right hd hk hi (le_of_not_gt h)) hl]
  by_contra he
  have ht : changed c m k z l := ⟨hl,hr,he⟩
  have hx : ∃ j, changed c m k z j := ⟨l,ht⟩
  apply hn
  rw [index, dif_pos hx]
  exact hx.choose_spec.unique hd hk ht

#print axioms left
#print axioms right
#print axioms changed.unique
#print axioms visible
#print axioms stable

end Future
end ForcedWord

end

section

/-!
## The extension cost of an ordinary word

At scale m the code records the starting residue modulo 2^(C U)
and the step. At the future indices it records a cut, the possible
changed index, the norm label at that index on both sides, and all
visible dyadic bins on both sides. The size bound is uniform over
the length multiplier once m exceeds a threshold depending on the
multiplier and the shift.
-/

open Finset Real Filter GeoLabel
open scoped Classical

namespace ForcedWord
namespace Through

variable {β : Type} {c : Config} {m k C N J : ℕ} {slow : ℕ → β} {F : Aux β}
  {P : Start → Prop}

structure Room (c : Config) (m : ℕ) : Prop where
  start : c.start ≤ m
  shift : 2*c.shift ≤ m
  length : c.B ≤ m
  cover : Covers m
  sphere : ∀ ℓ n : ℕ, 1 ≤ ℓ → (ℓ:ℝ) ≤ (m:ℝ)^(1.001:ℝ) → GeoLabel.sphere ℓ n < 2^m

theorem room_threshold (B shift : ℕ) :
    ∃ M : ℕ, ∀ c : Config, c.B = B → c.shift = shift → M ≤ c.start →
      ∀ m ≥ c.start, Room c m := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_covers.and eventually_sphere_cap)
  refine ⟨max M (max B (2*shift)), ?_⟩
  intro c hB hs hm m h
  have ht : M ≤ m := (le_max_left _ _).trans (hm.trans h)
  exact ⟨h,by omega,by omega,(hM m ht).1,(hM m ht).2⟩

namespace Room

variable (r : Room c m)

include r

theorem pos : 1 ≤ m := by have := r.start; have := c.start_large; omega

theorem edge_le : c.U m ≤ 2*m := by
  have hm := r.pos
  have hs := r.shift
  let n := m-c.shift-1
  have he : m ≤ 2^(m-c.shift) := by
    have hh : n+1 = m-c.shift := by unfold n; omega
    rw [← hh,pow_succ']
    have hp : n < 2^n := Nat.lt_two_pow_self
    omega
  have ht := (Nat.clog_le_iff_le_pow (by decide)).mpr he
  unfold Config.U edge
  omega

theorem length_le (hk : k ≤ c.h m) : k ≤ m^2 := by
  rw [sq]
  exact hk.trans (Nat.mul_le_mul_right m r.length)

theorem changed_visible {z : Start} (hd : AtScale m z.2)
    (ho : c.ordinary m z.1 z.2 k) :
    ((Future.index c m k z + 1 : ℕ):ℝ) ≤ (m:ℝ)^(1.001:ℝ) := by
  have := r.pos
  rw [Nat.cast_add,Nat.cast_one,show (1.001:ℝ) = 1001/1000 by norm_num]
  exact Future.visible (z := z) hd ho

theorem aux_bits {j : ℕ} (hj : 2^j ≤ m^2) : auxRes j ≤ 2^(cap m) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast r.pos
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.floor_le_of_le
  calc
    _ ≤ ((m:ℝ)^2)^(0.02:ℝ) :=
      rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) (by norm_num)
    _ ≤ (m:ℝ)^(0.125:ℝ) := by
      rw [← rpow_natCast_mul (Nat.cast_nonneg m)]
      exact rpow_le_rpow_of_exponent_le hm (by norm_num)
    _ ≤ (cap m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

end Room

theorem small_bits {f : Start → ℕ} {n : ℕ} (hf : ∀ z, P z → f z < 2^n) :
    Bits P f n := by
  refine ⟨_,below_bound hf,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,rpow_natCast]

def clipped (m : ℕ) (slow : ℕ → β) (F : Aux β) (n : ℕ) (j : Fin (cap m)) :=
  if 2^j.val ≤ m^2 then F.label slow j.val n else 0

theorem clipped_bits (r : Room c m) (slow : ℕ → β) (F : Aux β) (f : Start → ℕ) :
    Bits P (fun z => clipped m slow F (f z)) (9*m) := by
  have h (j : Fin (cap m)) :
      Bits P (fun z => clipped m slow F (f z) j) (cap m) := by
    apply small_bits
    intro z _
    unfold clipped
    split
    next hj => exact (F.label_lt _ _ _).trans_le (r.aux_bits hj)
    next => positivity
  apply (Bits.product (v := fun z => clipped m slow F (f z)) (u := fun _ => (cap m:ℝ)) h).bound
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← sq]
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast r.pos
  apply (cap_sq r.pos).trans
  exact mul_le_mul_of_nonneg_left
    ((rpow_le_rpow_of_exponent_le hm (by norm_num : (0.25:ℝ) ≤ 1)).trans_eq (rpow_one _))
    (by norm_num)

def code (c : Config) (C m k : ℕ) (slow : ℕ → β) (F : Aux β) (z : Start) :=
  let i := Future.index c m k z
  let y := Future.lastSite z k
  (z.1 % 2^(C*c.U m), z.2, Future.cut c m k z, i,
    sphere (i+1) z.1, sphere (i+1) y,
    clipped m slow F z.1, clipped m slow F y)

theorem sq_bound (m : ℕ) : m^2 < 2^(2*m) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)

theorem code_bits (r : Room c m) (hk : k ≤ c.h m)
    (hd : ∀ z, P z → AtScale m z.2)
    (ho : ∀ z, P z → c.ordinary m z.1 z.2 k)
    (C : ℕ) (slow : ℕ → β) (F : Aux β) :
    Bits P (code c C m k slow F) ((2*(C:ℝ)+26)*m) := by
  have hx : Bits P (fun z => z.1 % 2^(C*c.U m)) (↑(C*c.U m):ℝ) :=
    small_bits (fun _ _ => Nat.mod_lt _ (by positivity))
  have hd' : Bits P (fun z => z.2) (↑(2*m):ℝ) := by
    apply small_bits
    intro z hz
    exact (hd z hz).2.trans_lt (Nat.pow_lt_pow_right (by decide) (by have := r.pos; omega))
  have hc : Bits P (Future.cut c m k) (↑(2*m):ℝ) :=
    small_bits (fun z _ => (Future.cut_le c m k z).trans_lt
      ((r.length_le hk).trans_lt (sq_bound m)))
  have hi : Bits P (Future.index c m k) (↑(2*m):ℝ) := by
    apply small_bits
    intro z hz
    have hs := visible_sq r.pos (r.changed_visible (z := z) (hd z hz) (ho z hz))
    exact (Nat.le_of_succ_le hs).trans_lt (sq_bound m)
  have hg (f : Start → ℕ) :
      Bits P (fun z => sphere (Future.index c m k z + 1) (f z)) (m:ℝ) :=
    small_bits (fun z hz => r.sphere _ _ (Nat.succ_pos _)
      (r.changed_visible (z := z) (hd z hz) (ho z hz)))
  let y := fun z : Start => Future.lastSite z k
  have h₁ := clipped_bits (P := P) r slow F Prod.fst
  have h₂ := clipped_bits (P := P) r slow F y
  have h₃ := (hg Prod.fst).pair ((hg y).pair (h₁.pair h₂))
  apply (hx.pair (hd'.pair (hc.pair (hi.pair h₃)))).bound
  have hu : (c.U m:ℝ) ≤ 2*m := by exact_mod_cast r.edge_le
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg C)]

#print axioms room_threshold
#print axioms Room.edge_le
#print axioms clipped_bits
#print axioms code_bits

end Through
end ForcedWord

end

section

/-!
## Reading an enlarged word from the code

A slow word, one prescribed enlarged anchor, and the code of the
ordinary word determine its entire enlargement. Agreement of labels
between sites of a single word is obtained from their coarse side or
from the fixed anchor. Agreement between the two words through U is
obtained from the common residue and step.
-/

open Finset GeoLabel
open scoped Classical

namespace ForcedWord
namespace Through

abbrev Enlarged (β : Type) (J : ℕ) := β × (∀ j : ℕ, J ≤ j → ℕ) × (ℕ → ℕ)

variable {β : Type} {c : Config} {m k C N J i : ℕ} {slow : ℕ → β} {F : Aux β}
  {z y : Start} {u : Enlarged β J}

theorem first_inside (hf : Inside N z.1 z.2 k) (hi : i < k) : z.1 < N := by
  simpa using hf 0 (by omega)

theorem last_inside (hf : Inside N z.1 z.2 k) (hi : i < k) :
    Future.lastSite z k < N :=
  hf (k-1) (by omega)

private theorem sides {f : ℕ → ℕ}
    (hz : AtScale m z.2) (hy : AtScale m y.2)
    (hz' : Inside N z.1 z.2 k) (hy' : Inside N y.1 y.2 k)
    (hk : k ≤ c.h m) (hi : i < k)
    (hf : ∀ x < N, ∀ t < N, Future.q c m x = Future.q c m t → f x = f t)
    (hc : Future.cut c m k z = Future.cut c m k y)
    (ha : f z.1 = f y.1) (hb : f (Future.lastSite z k) = f (Future.lastSite y k)) :
    f (Future.site z i) = f (Future.site y i) := by
  by_cases h : i < Future.cut c m k z
  · have h' : i < Future.cut c m k y := hc ▸ h
    exact (hf _ (hz' i hi) _ (first_inside (z := z) hz' hi) (Future.left h)).trans
      (ha.trans (hf _ (hy' i hi) _ (first_inside (z := y) hy' hi) (Future.left h')).symm)

  · have h' : Future.cut c m k y ≤ i := hc ▸ le_of_not_gt h
    have he := hf _ (hz' i hi) _ (last_inside (z := z) hz' hi)
      (Future.right (z := z) hz hk hi (le_of_not_gt h))
    exact he.trans (hb.trans (hf _ (hy' i hi) _ (last_inside (z := y) hy' hi)
      (Future.right (z := y) hy hk hi h')).symm)

private theorem at_anchor {f : ℕ → ℕ} (project : Enlarged β J → ℕ)
    (hf : ∀ n, project (extend slow J F n) = f n)
    (h : WholeAt c N (extend slow J F) m k u z) (hi : i < k)
    (he : ∀ j < k, f (Future.site z j) = f z.1) :
    f (Future.site z i) = project u := by
  obtain ⟨j,hj,hju⟩ := h.anchor
  exact (he i hi).trans ((he j (mem_range.mp hj)).symm.trans
    ((hf _).symm.trans (congrArg project hju)))

private theorem site_mod {v : ℕ} (hr : z.1 % v = y.1 % v) (hd : z.2 = y.2) :
    Future.site z i % v = Future.site y i % v := by
  unfold Future.site
  rw [hd,Nat.add_mod,Nat.add_mod y.1,hr]

private theorem index_pos (j : ℕ) : 1 ≤ GeoLabel.index j := by
  unfold GeoLabel.index
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_pow₀ (by norm_num)

variable (r : Room c m) (g : Grid c N C J slow F)
  (hz : WholeAt c N (extend slow J F) m k u z)
  (hy : WholeAt c N (extend slow J F) m k u y)
  (hk : k ≤ c.h m) (hi : i < k)

include g hz hy hk hi in
private theorem read_sphere (j : ℕ) (hj : J ≤ j)
    (hr : z.1 % 2^(C*c.U m) = y.1 % 2^(C*c.U m)) (hd : z.2 = y.2)
    (hc : Future.cut c m k z = Future.cut c m k y)
    (hn : Future.index c m k z = Future.index c m k y)
    (ha : sphere (Future.index c m k z + 1) z.1 = sphere (Future.index c m k y + 1) y.1)
    (hb : sphere (Future.index c m k z + 1) (Future.lastSite z k) =
      sphere (Future.index c m k y + 1) (Future.lastSite y k)) :
    sphere (GeoLabel.index j) (Future.site z i) =
      sphere (GeoLabel.index j) (Future.site y i) := by
  by_cases h : GeoLabel.index j ≤ c.U m
  · exact sphere_mod (index_pos j) h g.large (site_mod hr hd)
  obtain ⟨l,hl⟩ : ∃ l : ℕ, GeoLabel.index j = l+1 :=
    ⟨_,(Nat.sub_add_cancel (index_pos j)).symm⟩
  have hl' : c.U m ≤ l := by omega
  have hret : c.retained (l+1) := hl ▸ g.geo j hj
  by_cases h₀ : l = Future.index c m k z
  · rw [hl]
    rw [← hn,← h₀] at ha hb
    exact sides (f := sphere (l+1)) hz.step hy.step hz.fit hy.fit hk hi
      (fun _ _ _ _ he => sphere_cell (cell_eq he hl')) hc ha hb
  · have h₁ : l ≠ Future.index c m k y := by rwa [← hn]
    let f := fun n => sphere (GeoLabel.index j) n
    let project : Enlarged β J → ℕ := fun w => w.2.1 j hj

    have hs (a : Start) (hstep : AtScale m a.2) (hne : l ≠ Future.index c m k a)
        (p : ℕ) (hp : p < k) : f (Future.site a p) = f a.1 := by
      unfold f
      rw [hl]
      exact sphere_cell (Future.stable (z := a) hstep hk hp hl' hret hne)
    exact (at_anchor (f := f) project (fun _ => rfl) hz hi (hs z hz.step h₀)).trans
      (at_anchor (f := f) project (fun _ => rfl) hy hi (hs y hy.step h₁)).symm

include r g hk hz hy hi in
private theorem read_aux (j : ℕ)
    (hs : slow (Future.site z i) = slow (Future.site y i))
    (hr : z.1 % 2^(C*c.U m) = y.1 % 2^(C*c.U m)) (hd : z.2 = y.2)
    (hc : Future.cut c m k z = Future.cut c m k y)
    (ha : clipped m slow F z.1 = clipped m slow F y.1)
    (hb : clipped m slow F (Future.lastSite z k) = clipped m slow F (Future.lastSite y k)) :
    F.label slow j (Future.site z i) = F.label slow j (Future.site y i) := by
  by_cases hj : F.first ≤ j
  · by_cases h : 2^j ≤ c.U m
    · exact g.low_label (hz.fit i hi) hs h (site_mod hr hd)
    by_cases h' : 2^j ≤ m^2
    · have hj' : j < cap m := r.cover.dyadic h'
      have ha' := congrFun ha ⟨j,hj'⟩
      have hb' := congrFun hb ⟨j,hj'⟩
      simp only [clipped,h',if_true] at ha' hb'
      refine sides (f := F.label slow j) hz.step hy.step hz.fit hy.fit hk hi ?_ hc ha' hb'
      intro x hx y hy he
      exact g.high_label j hj x hx y hy (fun l _ hl => cell_eq he (by omega))

    · let f := F.label slow j
      let project : Enlarged β J → ℕ := fun w => w.2.2 j
      have hs' (a : Start) (ha : WholeAt c N (extend slow J F) m k u a)
          (p : ℕ) (hp : p < k) : f (Future.site a p) = f a.1 := by
        refine g.high_label j hj _ (ha.fit p hp) _ (first_inside (z := a) ha.fit hp) ?_
        intro l hl ht
        apply ha.ordinary p hp l hl
        by_contra! hlt
        have hv : (↑(l+1 : ℕ):ℝ) ≤ (m:ℝ)^(1.001:ℝ) := by
          rw [Nat.cast_add,Nat.cast_one,show (1.001:ℝ) = 1001/1000 by norm_num]
          exact hlt
        exact h' (ht.trans (visible_sq r.pos hv))
      exact (at_anchor (f := f) project (fun _ => rfl) hz hi (hs' z hz)).trans
        (at_anchor (f := f) project (fun _ => rfl) hy hi (hs' y hy)).symm
  · simp [Aux.label,hj]

include r g hz hy hk in
theorem recover
    (hs : line slow k z = line slow k y)
    (he : code c C m k slow F z = code c C m k slow F y) :
    line (extend slow J F) k z = line (extend slow J F) k y := by
  simp only [code,Prod.mk.injEq] at he
  obtain ⟨hr,hd,hc,hn,h₁,h₂,h₃,h₄⟩ := he
  funext i
  refine Prod.ext (congrFun hs i) (Prod.ext ?_ ?_)
  · funext j hj
    exact read_sphere g hz hy hk i.isLt j hj hr hd hc hn h₁ h₂
  · funext j
    exact read_aux r g hz hy hk i.isLt j (congrFun hs i) hr hd hc h₃ h₄

#print axioms recover

end Through
end ForcedWord

end

section

/-!
## One-letter incidence of ordinary enlarged words

For any fixed multiplier and rounding shift, sufficiently late scales
allow the fixed-length ordinary-word estimate with exponent 2C+40
uniform over intervals and admissible choices of auxiliary frequencies.
The only word-count input is an estimate for slow letters at one fixed
prescribed position. The position may vary in the output.
-/

open Finset GeoLabel
open scoped Classical

namespace ForcedWord
namespace Through

variable {β : Type} {c : Config} {m k C N J : ℕ} {slow : ℕ → β} {F : Aux β}
  {u : Enlarged β J}

/-- Fixed-position incidence for the unextended slow word. -/
def SlowBits (c : Config) (N : ℕ) (slow : ℕ → β) : Prop :=
  ∀ m ≥ c.start, ∀ k, 2 ≤ k → k ≤ c.h m → ∀ i < k, ∀ b : β,
    Bits (fun z : Start => AtScale m z.2 ∧ Inside N z.1 z.2 k ∧
      c.ordinary m z.1 z.2 k ∧ slow (z.1+i*z.2) = b) (line slow k) (9*m)

theorem slow_line (r : Room c m) (hk : k ≤ c.h m) (hk' : 2 ≤ k)
    (h : SlowBits c N slow) (F : Aux β) (u : Enlarged β J) :
    Bits (WholeAt c N (extend slow J F) m k u) (line slow k) (11*m) := by
  let P := WholeAt c N (extend slow J F) m k u
  have hex (z : Start) : ∃ i < k, P z → slow (z.1+i*z.2) = u.1 := by
    by_cases hz : P z
    · obtain ⟨i,hi,he⟩ := hz.anchor
      exact ⟨i, mem_range.mp hi,fun _ => congrArg Prod.fst he⟩
    · exact ⟨0, by omega,fun he => (hz he).elim⟩
  choose f hf h₁ using hex
  have hi : Bits P f (↑(2*m):ℝ) :=
    small_bits (fun z _ => (hf z).trans ((r.length_le hk).trans_lt (sq_bound m)))
  have he (i : ℕ) : Bits (fun z => P z ∧ f z = i) (line slow k) (9*m) := by
    by_cases hi : i < k
    · apply (h m r.start k hk' hk i hi u.1).restrict
      rintro z ⟨hz,rfl⟩
      exact ⟨hz.step,hz.fit,hz.ordinary,h₁ z hz⟩
    · exact ⟨0,⟨∅,by simp,fun z hz => (hi (hz.2 ▸ hf z)).elim⟩,by rw [Nat.cast_zero]; positivity⟩
  exact (hi.branch he).bound (by push_cast; linarith)

theorem one_site (hk : k < 2) (v : ℕ → β) (b : β) :
    Bits (WholeAt c N v m k b) (line v k) 0 := by
  have hx (z : Start) (hz : WholeAt c N v m k b z) (i : Fin k) : line v k z i = b := by
    obtain ⟨j,hj,he⟩ := hz.anchor
    have := mem_range.mp hj
    have hji : i.val = j := by omega
    unfold line
    rwa [hji]
  exact Bits.constant (fun z hz y hy => funext fun i => (hx z hz i).trans (hx y hy i).symm)

/-- Fixed-length estimates through one prescribed enlarged letter. -/
theorem whole (h : ∀ m ≥ c.start, Room c m) (g : Grid c N C J slow F)
    (hs : SlowBits c N slow) :
    Whole c N (extend slow J F) (2*(C:ℝ)+40) := by
  intro m hm k hk u
  by_cases hk' : 2 ≤ k
  · have r := h m hm
    have hv := slow_line r hk hk' hs F u
    have hc := code_bits (P := WholeAt c N (extend slow J F) m k u) r hk
      (fun _ hz => hz.step) (fun _ hz => hz.ordinary) C slow F
    apply ((hv.pair hc).determines (g := line (extend slow J F) k) ?_).bound
    · linarith only [Nat.cast_nonneg (α := ℝ) m]
    · intro z hz y hy he
      exact recover r g hz hy hk (Prod.mk.inj he).1 (Prod.mk.inj he).2
  · exact (one_site (c := c) (m := m) (N := N) (lt_of_not_ge hk') (extend slow J F) u).bound
      (mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) C; linarith) (Nat.cast_nonneg m))

theorem whole_after (B shift : ℕ) :
    ∃ M : ℕ, ∀ c : Config, c.B = B → c.shift = shift → M ≤ c.start →
      ∀ {β : Type} {N C J : ℕ} {slow : ℕ → β} {F : Aux β}, Grid c N C J slow F →
        SlowBits c N slow → Whole c N (extend slow J F) (2*(C:ℝ)+40) := by
  obtain ⟨M,hM⟩ := room_threshold B shift
  exact ⟨M,fun c hB hs h₀ _ _ _ _ _ _ => whole (hM c hB hs h₀)⟩

#print axioms slow_line
#print axioms whole
#print axioms whole_after

end Through
end ForcedWord

end
