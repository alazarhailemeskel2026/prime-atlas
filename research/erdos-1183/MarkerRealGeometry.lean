import MarkerRealVisible
import GeoLabelPacket

/-!
# A geometric record through one slow letter

Prescribing one further uniform cell at every geometric index up to
u reduces the lower indices to the two-cell bound. Above u an equal
pair anywhere on the extension suffices. Taking u=m^1.001 makes the
latter condition empty in the unrestricted case. Both statements
include the infinite ordinary tail and the dyadic parity words.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {α : Type} {P : α → Prop} {k m j₀ : ℕ} {u : ℝ}

def visible (m : ℕ) := (m:ℝ) ^ (1.001:ℝ)

def frame (m j₀ : ℕ) := lowerIndices m j₀ (visible m)

theorem mem_frame (hm : 1 ≤ m) (hcov : Covers m) {t : ℕ} :
    t ∈ frame m j₀ ↔ j₀ ≤ t ∧ (index t:ℝ) ≤ visible m := by
  rw [frame,lowerIndices,mem_filter]
  exact and_iff_right_of_imp (fun h => mem_range.mpr (hcov t (visible_sq hm h.2)))

variable (x d : α → ℝ)

/-- A repeated pair above the free-site threshold. -/
def Repeats (P : α → Prop) (m j₀ : ℕ) (u : ℝ) (i j : Fin k) : Prop :=
  ∀ a, P a → ∀ t ≥ j₀, u < (index t:ℝ) → (index t:ℝ) ≤ visible m →
    geoWord x d (index t) k a i = geoWord x d (index t) k a j

theorem geo_cover (hm : 16 ≤ m) (hk : k ≤ m^2) (hcov : Covers m)
    (hl : ∀ t ≥ j₀, Large (index t)) (ho : FixedAbove x d P k m j₀ index)
    (z r i j : Fin k) (hzr : z ≠ r) (hij : i ≠ j)
    (hz : ∀ a, P a → ∀ b, P b → ∀ t ≥ j₀,
      geoWord x d (index t) k a z = geoWord x d (index t) k b z)
    (hr : ∀ a, P a → ∀ b, P b →
        snapshot x d m j₀ u r.val a = snapshot x d m j₀ u r.val b)
    (he : Repeats x d P m j₀ u i j) :
    Cost P (geometry x d k j₀) ((m^(515 * cap m))^cap m) := by
  let A := frame m j₀
  let data (a : α) (t : ↥A) := geoWord x d (index t.val) k a
  have h1 : 1 ≤ m := by omega
  have hc (t : ↥A) : Cost P (fun a => data a t) (m^(515 * cap m)) := by
    have ht := (mem_frame h1 hcov).mp t.property
    have hL := hl _ ht.1
    have hz' (a) (ha : P a) (b) (hb : P b) := hz a ha b hb _ ht.1
    refine Cost.bound ?_ (index_bound hm hk (visible_sq h1 ht.2))
    by_cases hv : (index t.val:ℝ) ≤ u
    · have hm' : t.val ∈ lowerIndices m j₀ u :=
        mem_filter.mpr ⟨(mem_filter.mp t.property).1,ht.1,hv⟩
      apply one_index x d hL z r z hzr
      · intro a ha b hb l
        have hx := congrArg Prod.fst (hz' a ha b hb)
        have hy : xObs (index t.val) (x a) (d a) r.val = xObs (index t.val) (x b) (d b) r.val :=
          congrFun (hr a ha b hb) ⟨t.val,hm'⟩
        change xObs (index t.val) (x a) (d a) z.val = xObs (index t.val) (x b) (d b) z.val at hx
        rw [hx,hy]
      · exact fun a ha b hb => congrArg Prod.fst (hz' a ha b hb)
    · exact one_repeat x d hL i j z hij (fun a ha => he a ha _ ht.1 (lt_of_not_ge hv) ht.2) hz'
  have hAll := dependent_cover (v:=data) (u:=fun _ => m^(515 * cap m)) hc
  rw [prod_const,card_univ,Fintype.card_coe] at hAll
  have hsize : A.card ≤ cap m := (card_filter_le _ _).trans_eq (card_range _)
  refine (hAll.bound (Nat.pow_le_pow_right (by positivity) hsize)).determines ?_
  intro a ha b hb h
  funext t ht
  by_cases hA : t ∈ A
  · exact congrFun h ⟨t,hA⟩
  · have hgt : visible m < (index t:ℝ) := lt_of_not_ge
      (fun hw => hA ((mem_frame h1 hcov).mpr ⟨ht,hw⟩))
    funext s
    exact (reading_eq_of_ticks (ho a ha t ht hgt s z)).trans
      ((hz a ha b hb _ ht).trans (reading_eq_of_ticks (ho b hb t ht hgt z s)))


def geometricRate (m : ℕ) (u : ℝ) :=
  meshConstant * u^(0.971:ℝ) + ((619 * cap m^2:ℕ):ℝ) * logb 2 m

variable (S : GeoLabel.Schedule) (X D : α → ℕ)

theorem extra_bits (hm : 16 ≤ m) (hk : k ≤ m^2) (hcov : Covers m) (hu : 1 ≤ u)
    (ho : S.Ordinary X D m k P) (z i j : Fin k) (hij : i ≠ j)
    (hz : ∀ a, P a → ∀ b, P b → S.extra X D a z.val = S.extra X D b z.val)
    (he : Repeats (fun a => X a) (fun a => D a) P m S.geo u i j) :
    Bits P (fun a (r : Fin k) => S.extra X D a r.val) (geometricRate m u) := by
  obtain ⟨r,hr⟩ : ∃ r : Fin k, z ≠ r := by
    by_cases h : z = i
    · exact ⟨j,by rw [h]; exact hij⟩
    · exact ⟨i,h⟩
  let v := snapshot (fun a => X a) (fun a => D a) m S.geo u r.val
  unfold geometricRate
  refine (snapshot_bits (m:=m) (P:=P) hu S.large (fun a => X a) (fun a => D a) r.val).branch ?_
  intro w
  let Q (a : α) := P a ∧ v a = w
  have hg := geo_cover (P:=Q) (u:=u) (fun a => X a) (fun a => D a) hm hk hcov S.large
    (fun a ha => ho.1 a ha.1) z r i j hr hij
    (fun a ha b hb t ht => congrFun (congrFun (congrArg Prod.fst (hz a ha.1 b hb.1)) t) ht)
    (fun _ ha _ hb => ha.2.trans hb.2.symm)
    (fun a ha => he a ha.1)
  have hd := dyadic_anchor (P:=Q) (fun a => X a) (fun a => D a) hm hk hcov
    (fun a ha => ho.2 a ha.1) z
    (fun a ha b hb t ht => congrFun (congrFun (congrArg Prod.snd (hz a ha.1 b hb.1)) t) ht)
  have hcost := (hg.pair hd).bound (extra_bound hm)
  unfold extraPrice at hcost
  refine (Bits.of_power (show 1 ≤ m by omega) hcost).determines ?_
  intro a _ b _ hw
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hw
  funext l
  exact Prod.ext (funext fun t => funext fun ht => congrFun (congrFun (congrFun h₁ t) ht) l)
    (funext fun t => funext fun ht => congrFun (congrFun (congrFun h₂ t) ht) l)

theorem extra_full (hm : 16 ≤ m) (hk : k ≤ m^2) (h2 : 2 ≤ k)
    (hcov : Covers m) (ho : S.Ordinary X D m k P) (z : Fin k)
    (hz : ∀ a, P a → ∀ b, P b → S.extra X D a z.val = S.extra X D b z.val) :
    Bits P (fun a (r : Fin k) => S.extra X D a r.val) (geometricRate m (visible m)) := by
  have hv : 1 ≤ visible m := one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) (by norm_num)
  exact extra_bits S X D hm hk hcov hv ho z ⟨0,by omega⟩ ⟨1,by omega⟩
    (by simp) hz (fun _ _ _ _ h t => (not_lt_of_ge t h).elim)

#print axioms extra_bits
#print axioms extra_full

end MarkerReal
end