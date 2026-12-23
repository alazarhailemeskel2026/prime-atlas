import MarkerRealAsymptotic
import MarkerRealCounts

/-!
# Realizing the positional budgets on a finite interval

An experiment uses the finite slow-site alphabet, upper projection,
early indices and canonical code on the same table. Equality of actual
site labels is converted back to sample equality only inside the tested
interval. For a fixed-class anchor the defining omission rule excludes
the only mark whose active witness could fail at that position.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {σ γ : Type} [Fintype σ] {N m k : ℕ} {c : ℝ}
  {S : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}

abbrev Alphabet (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ) (N : ℕ) :=
  RealizedLabels.Sites N (RealizedLabels.slow S M)

def actual (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ) (r : ForcedWord.Config)
    (N cutoff : ℕ) (ℓ : ℝ) (runs : Finset Run) : Experiment (Alphabet S M N) where
  c := r
  N := N
  M := cutoff
  ratio := ℓ
  slow := RealizedLabels.site N (RealizedLabels.slow S M)
  upper := RealizedLabels.upper S M
  early m := M.early (r.U m)
  classes := code M r
  runs := runs

structure Compatible (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ) (N : ℕ)
    (E : Experiment (Alphabet S M N)) : Prop where
  endpt : E.N = N
  slow : E.slow = RealizedLabels.site N (RealizedLabels.slow S M)
  upper : E.upper = RealizedLabels.upper S M
  early : ∀ m, E.early m = M.early (E.c.U m)
  classes : E.classes = code M E.c

theorem actual_compatible (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ)
    (r : ForcedWord.Config) (N cutoff : ℕ) (ℓ : ℝ) (runs : Finset Run) :
    Compatible S M N (actual S M r N cutoff ℓ runs) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

namespace Compatible

variable {E : Experiment (Alphabet S M N)} (hE : Compatible S M N E)
  {a b : Run} {R : Request} {u v : Alphabet S M N} {P : Run → Prop}

include hE

section
variable {z i j : ℕ}

theorem inside (ha : a.Valid E.c E.N E.M) (hz : z < a.k) : a.pos z < N :=
  (ha.fits z hz).trans_eq hE.endpt

theorem read_eq (ha : a.Valid E.c E.N E.M) (hi : i < a.k)
    (hb : b.Valid E.c E.N E.M) (hj : j < b.k) :
    E.readAt a i = E.readAt b j ↔
      RealizedLabels.slow S M (a.pos i) = RealizedLabels.slow S M (b.pos j) := by
  rw [Experiment.readAt,Experiment.readAt,hE.slow]
  exact RealizedLabels.site_eq _ (hE.inside ha hi) (hE.inside hb hj)

theorem projected {r : ℝ} (ha : a.Valid E.c E.N E.M) (hi : i < a.k) (hj : j < a.k)
    (he : E.upper r (E.readAt a i) = E.upper r (E.readAt a j)) :
    RealizedLabels.high S M r (a.pos i) = RealizedLabels.high S M r (a.pos j) := by
  rw [Experiment.readAt,Experiment.readAt,hE.slow,hE.upper] at he
  exact (RealizedLabels.upper_eq S M r (hE.inside ha hi) (hE.inside ha hj)).mp he

theorem read_matrix (ha : a.Valid E.c E.N E.M) (hi : i < a.k)
    (hb : b.Valid E.c E.N E.M) (hj : j < b.k)
    (he : E.readAt a i = E.readAt b j) {l : ℕ} (hl : M.first ≤ l) :
    M.value a.x a.d i l = M.value b.x b.d j l := by
  have hh := (hE.read_eq ha hi hb hj).mp he
  have hc := ((RealizedLabels.slow_eq S M _ _).mp hh).1 l hl
  unfold Run.pos at hc
  rwa [RealizedLabels.value_at,RealizedLabels.value_at] at hc

theorem class_eq (ha : a.m = m) (hk : a.k = k) :
    E.classOf a = encode M (E.c.h m) (E.c.U m) k a.x a.d := by
  rw [Experiment.classOf,hE.classes,ha,hk]
  rfl

theorem omit_bound (hU : Window m (E.c.U m)) (k : ℕ) (f : Code) :
    ((E.omitted m k f).card : ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ) := by
  apply (Nat.cast_le.mpr (E.omitted_card m k f)).trans
  rw [hE.early,← Fintype.card_coe]
  exact M.early_card hU.high

end

variable {z i j : Fin k}

theorem anchored (H : ∀ a, P a → E.Probe R u v m z.val i.val j.val a) :
    Constant P (fun a => RealizedLabels.slow S M (a.x + z.val*a.d)) := by
  intro a ha b hb
  have ha' := H a ha
  have hb' := H b hb
  exact (hE.read_eq ha'.ok ha'.at_site hb'.ok hb'.at_site).mp
    (ha'.through.trans hb'.through.symm)

theorem repetition (H : ∀ a, P a → E.Probe R u v m z.val i.val j.val a) :
    Repeats (fun a : Run => (a.x:ℝ)) (fun a : Run => (a.d:ℝ)) P m S.geo (R.level m) i j := by
  intro a ha t ht hl htop
  cases R with
  | one | two | fixed => exact (not_lt_of_ge htop hl).elim
  | high r =>
    have hw := H a ha
    have hp := hE.projected (r:=r) hw.ok (hw.pair.trans hw.last) hw.last hw.extra
    have hv := ((RealizedLabels.high_eq S M r _ _).mp hp).2.1 t ht hl.le
    unfold Run.pos at hv
    rw [RealizedLabels.reading_at,RealizedLabels.reading_at] at hv
    exact hv

theorem accounted (H : ∀ a, P a → E.Probe R u v m z.val i.val j.val a)
    (hk : ∀ a, P a → a.k = k) :
    Accounted M Run.x Run.d P (E.c.h m) (E.c.U m) R z i j := by
  intro l hl
  have ht := (M.early_iff.mp hl).1
  cases R with
  | one => exact trivial
  | two =>
    have hv (a : Run) (ha : P a) :
        E.readAt a i.val = (if z.val = i.val then u else v) ∧
        E.readAt a j.val = (if z.val = i.val then v else u) := by
      have hw := H a ha
      rcases hw.extra with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [if_pos h₁,if_pos h₁,← h₁]
        exact ⟨hw.through,h₂⟩
      · have hne : z.val ≠ i.val := by rw [h₁]; exact hw.pair.ne.symm
        rw [if_neg hne,if_neg hne,← h₁]
        exact ⟨h₂,hw.through⟩
    constructor
    · intro a ha b hb
      have ha' := H a ha
      have hb' := H b hb
      exact hE.read_matrix ha'.ok (ha'.pair.trans ha'.last) hb'.ok (hb'.pair.trans hb'.last)
        ((hv a ha).1.trans (hv b hb).1.symm) ht
    · intro a ha b hb
      have ha' := H a ha
      have hb' := H b hb
      exact hE.read_matrix ha'.ok ha'.last hb'.ok hb'.last
        ((hv a ha).2.trans (hv b hb).2.symm) ht
  | high r =>
    rw [Request.rule]
    split
    · exact trivial
    · rename_i hgt
      intro a ha
      have hw := H a ha
      have hp := hE.projected (r:=r) hw.ok (hw.pair.trans hw.last) hw.last hw.extra
      have hr : r ≤ ((l^4:ℕ):ℝ) := by
        rw [Nat.cast_pow]
        exact (lt_of_not_ge hgt).le
      have hv := ((RealizedLabels.high_eq S M r _ _).mp hp).1 l ht hr
      unfold Run.pos at hv
      rwa [RealizedLabels.value_at,RealizedLabels.value_at] at hv
  | fixed f =>
    rw [Request.rule]
    split
    · exact trivial
    · rename_i hmark
      intro a ha
      have hw := H a ha
      have hh : E.classOf a = f ∧ z.val ∉ E.omitted m a.k f := hw.extra
      dsimp only
      rw [← hE.class_eq hw.scale (hk a ha),hh.1]
      refine ⟨hmark,?_⟩
      intro hz
      exact hh.2 (mem_filter.mpr ⟨mem_range.mpr hw.at_site,l,by rw [hE.early]; exact hl,hz⟩)

theorem probe_bits (h : Calibrated M c) (hr : RealizedLabels.Retained E.c S M)
    (hm : 16 ≤ m) (ht : E.c.h m ≤ m^2) (hcov : Covers m)
    (hl : 1 ≤ R.level m)
    (H : ∀ a, P a → E.Probe R u v m z.val i.val j.val a)
    (hk : ∀ a, P a → a.k = k) (b : Run) (hb : P b) :
    Bits P (E.observe k) (cost M (E.c.U m) m R) := by
  have hw := H b hb
  have hk' : k ≤ E.c.h m := by
    rw [← hk b hb,← hw.scale]
    exact E.c.main_le_h hw.ok.main
  have ho (a) (ha : P a) : E.c.ordinary m a.x a.d k := by
    rw [← (H a ha).scale,← hk a ha]
    exact (H a ha).ok.ordinary
  have hs (a) (ha : P a) : ((k:ℝ)-1)*a.d < (2:ℝ)^E.c.U m := by
    rw [← (H a ha).scale,← hk a ha]
    exact (H a ha).ok.span
  have hh := combined_bits Run.x Run.d h hr hm hk' ht hcov ho hs R z i j hw.pair
    hl (hE.anchored H) (hE.accounted H hk) (hE.repetition H)
  apply hh.determines
  intro a ha a' ha' he
  obtain ⟨he,hc⟩ := Prod.mk.inj he
  refine Prod.ext ?_ ?_
  · funext t
    have hi : t.val < a.k := by rw [hk a ha]; exact t.isLt
    have hj : t.val < a'.k := by rw [hk a' ha']; exact t.isLt
    exact (hE.read_eq (H a ha).ok hi (H a' ha').ok hj).mpr (congrFun he t)
  · exact (hE.class_eq (H a ha).scale (hk a ha)).trans
      (hc.trans (hE.class_eq (H a' ha').scale (hk a' ha')).symm)

theorem budget (h : Calibrated M c) (hr : RealizedLabels.Retained E.c S M)
    (hm : 16 ≤ m) (ht : E.c.h m ≤ m^2) (hcov : Covers m)
    (R : Request) (hl : 1 ≤ R.level m) :
    E.Budget R m (cost M (E.c.U m) m R) := by
  intro k z i j u v P H hk
  by_cases hp : ∃ b, P b
  swap
  · exact bits_empty hp _ _
  obtain ⟨b,hb⟩ := hp
  have hw := H b hb
  have hz := hw.at_site.trans_eq (hk b hb)
  have hj := hw.last.trans_eq (hk b hb)
  have hi := hw.pair.trans hj
  exact hE.probe_bits (z:=⟨z,hz⟩) (i:=⟨i,hi⟩) (j:=⟨j,hj⟩)
    h hr hm ht hcov hl H hk b hb

#print axioms repetition
#print axioms accounted
#print axioms omit_bound
#print axioms budget

end Compatible
end MarkerReal
end