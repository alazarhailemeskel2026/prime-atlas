import MonitorExpPrepare
import MonitorExpRead
import WindowMomentMonitor

/-!
# The late clause in a main window

The pointwise implication for one schedule start and one earlier
stage uses the corresponding observed prefix. The prefix product
identity is the same one as for the individual cap. No event defined
by the current signs enters the choice of the tests.
-/

set_option autoImplicit false
open Finset WindowMoment StageRaw StageLaw LabelPrefix
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {V I L W X β Λ Q : Type} [LinearOrder V] [Fintype X]
  {N m j i d k M₀ : ℕ} {key : Keys L V N} {F : Family key W X}
  {G : LabelPrefix.Group F} {p : ℝ → V → β} {C E : ℝ}

/-- Through the realized position map every allowed anchor is read
once. This includes anchors that are ineligible at the test. -/
theorem anchor_image (F : Family key W X) (G : LabelPrefix.Group F) (hd : F.Distinct)
    {a : X} {R : Finset (Fin k)} (hi : G.placed (F.base a) = R.image Fin.val)
    (idx : Fin k → V) (he : ∀ l ∈ R, idx l = key.site i (F.pos a l)) :
    G.anchor (F.read i a) = R.image idx ∧ Set.InjOn idx (↑R : Set (Fin k)) := by
  have hp (l : Fin k) (hl : l ∈ R) : (l:ℕ) < F.len (F.base a) := by
    have ht : (l:ℕ) ∈ G.placed (F.base a) := by
      rw [hi]
      exact mem_image_of_mem _ hl
    exact (G.mem_placed.mp ht).1
  have hh (l : Fin k) (hl : l ∈ R) : F.value (F.read i a) l = idx l :=
    (F.value_read _ _ (hp l hl)).trans (he l hl).symm

  constructor
  · ext v
    constructor
    · intro hv
      obtain ⟨z,hz,hv⟩ := G.mem_anchor.mp hv
      rw [F.root_read,hi] at hz
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨l,hl,(hh l hl).symm.trans hv⟩
    · intro hv
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
      apply G.mem_anchor.mpr
      exact ⟨l,by rw [F.root_read,hi]; exact mem_image_of_mem _ hl,hh l hl⟩
  · intro l hl l' hl' h
    have h₁ (l : Fin k) (hl : l ∈ R) :
        l.val ∈ range (F.len (F.root (F.read i a))) := by
      rw [F.root_read]
      exact mem_range.mpr (hp _ hl)
    exact Fin.ext (F.value_inj hd _ (h₁ _ hl) (h₁ _ hl')
      ((hh _ hl).trans (h.trans (hh _ hl').symm)))

omit [LinearOrder V] [Fintype X] in
theorem mask_eq (F : Family key W X) (G : LabelPrefix.Group F)
    {a : X} {O : Finset (Fin k)} (hlen : F.len (F.base a) = k)
    (ho : ∀ l : Fin k, l ∉ O ↔ F.letter (F.base a) l.val ∈ G.allowed (F.base a)) :
    G.placed (F.base a) = (univ \ O).image Fin.val := by
  ext z
  rw [G.mem_placed,hlen]
  constructor
  · rintro ⟨hz,hm⟩
    exact mem_image.mpr ⟨⟨z,hz⟩,mem_sdiff.mpr ⟨mem_univ _,(ho _).mpr hm⟩,rfl⟩
  · intro hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact ⟨l.isLt,(ho l).mp (mem_sdiff.mp hl).2⟩

/-- The full test already selected on an earlier history is passed
in the current raw setting. The lower bound on |U| is independent of
the signs chosen now. -/
theorem packet_safe {R : Packet p C E m} {L₀ : Finset ℕ} {s : ∀ n, Slice p C E n}
    (ht : LateThreshold (K C) E M₀) (hm : M₀ ≤ m) (hd : m ∈ L₀)
    (hsub : R.tests ⊆ (s m).tests)
    {x : PredictableSigns.Config V}
    (hx : ∀ a ∈ collect L₀ s, StageRaw.Balanced a.2 x) {U : Finset V}
    (hu : U ∈ R.tests) :
    StageRaw.Balanced U x ∧ (m:ℝ) ^ (0.998:ℝ) ≤ 2 * U.card := by
  refine ⟨hx (m,U) (mem_collect.mpr ⟨hd,hsub hu⟩),?_⟩
  linarith only [(R.fits U hu).marker, ht.omissions m hm]

variable {f : ℕ → V → ℝ} {B : ℝ} {S : WindowMoment.Schedule Λ Q d k} {T : Finset ℕ}
  {g : Fin d → Fin k → ℕ → ℝ} {x : Fin d} {a : X}

omit [LinearOrder V] in
theorem schedule_product (S : WindowMoment.Schedule Λ Q d k) (G : LabelPrefix.Group F)
    (hd : F.Distinct) (h₁ : F.len (F.base a) = k)
    (ho : ∀ l : Fin k, l ∉ S.omitted x ↔ F.letter (F.base a) l.val ∈ G.allowed (F.base a))
    (ht : ∀ r ≤ j, r ∈ T)
    (hf : ∀ r ≤ j, ∀ l ∈ univ \ S.omitted x, g x l r = f r (key.site r (F.pos a l))) :
    S.pref T g x j = G.product f (F.read j a) := by
  rw [← G.recover]
  exact S.pref_of_letters (fun r l => key.site r (F.pos a l)) f hf
    (G.ordered_product f hd a h₁ T ht _ ho)

/-- The implication supplied to Schedule.monitored_of_scores. No
probabilistic conditioning on the present draw is used. -/
theorem trigger (h : Ready G f B p C m S.test j) (eligible : V → Prop)
    (hs : G.select (F.base a)) (hd : F.Distinct) (h₁ : F.len (F.base a) = k)
    (ho : ∀ l : Fin k, l ∉ S.omitted x ↔ F.letter (F.base a) l.val ∈ G.allowed (F.base a))
    (hb : S.B x = B) (hu : S.u = (m:ℝ) ^ (0.988:ℝ)) (hv : S.v = (m:ℝ) ^ (0.992:ℝ))
    (ht : ∀ r ≤ j, r ∈ T)
    (hf : ∀ r ≤ j, ∀ l ∈ univ \ S.omitted x, g x l r = f r (key.site r (F.pos a l)))
    (he : (prepare h eligible).enough E (F.read S.test a))
    (P : Signing ℕ V I) (w : History ℕ V) (s : Bool) (z : Fin k → I)
    (hz : ∀ l ∈ univ \ S.omitted x, P.index S.test (z l) = key.site S.test (F.pos a l))
    (ha : ∀ l ∈ univ \ S.omitted x, P.active S.test (before P.base S.test w) (z l) ↔
      eligible (P.index S.test (z l)))
    (hl : ∀ l ∈ univ \ S.omitted x, P.active S.test (before P.base S.test w) (z l) →
      P.decision S.test (before P.base S.test w) (P.index S.test (z l)) (w S.test) = true)
    (hg : ∀ l ∈ univ \ S.omitted x,
      g x l S.test = MonitorLists.factor (1-2*S.ρ) s (P.read S.test (z l) w))

    (hsafe : ∀ U ∈ ((prepare h eligible).packet E).tests,
      StageRaw.Balanced U (w S.test) ∧ (m:ℝ) ^ (0.998:ℝ) ≤ 2 * U.card)
    (hfire : (2:ℝ) ^ (S.B x - S.u) < S.pref T g x j) :
    Monitor.Balanced (fun l => g x l S.test) (univ \ S.omitted x) S.ρ S.v := by
  have hp := schedule_product S G hd h₁ ho ht hf
  rw [hp,hb,hu] at hfire
  obtain ⟨hraw,hsize⟩ := hsafe _ (read_tested h eligible hs he hfire)
  obtain ⟨hae,hi⟩ := anchor_image F G hd (mask_eq F G h₁ ho)
    (fun l => P.index S.test (z l)) hz
  rw [hv]
  exact realized P w s S.test m z _ eligible hi ha hl
    (by unfold LabelPrefix.Group.sites; rw [hae]) hraw hsize (prepare h eligible).scale hg

#print axioms anchor_image
#print axioms schedule_product
#print axioms trigger
end MonitorExp.Late
