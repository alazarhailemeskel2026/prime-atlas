import DCBase

/-! Count the square construction modulo 2^(W²). If a label is present,
the only variable contribution requires data, a private point and a control.
Without a label, every base subset is free. -/
namespace DC
noncomputable section
open scoped Classical
variable {W : ℕ}

private theorem split_card {α : Type} [Finite α] (p q : α → Prop) :
    Nat.card {s // p s} = Nat.card {s // p s ∧ q s} + Nat.card {s // p s ∧ ¬ q s} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun s => ¬ q s)),
    ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun s : Subtype p => q s.val)).symm

def freePart (δ : Bits W) (s : Choice W) : Prop :=
  OK δ s ∧ ¬s.labels.Nonempty

def offset (δ : Bits W) := Nat.card {s : Choice W // freePart δ s ∧ s.base = ∅}

private theorem new_base {δ : Bits W} {s : Choice W} (h : freePart δ s)
    (b : Set (Fin (W*W))) : freePart δ {s with base := b} :=
  ⟨⟨fun _ _ t ht => (h.2 ⟨t,ht⟩).elim, h.1.2⟩, h.2⟩

private def baseEquiv (δ : Bits W) :
    {s : Choice W // freePart δ s} ≃
      Set (Fin (W*W)) × {s : Choice W // freePart δ s ∧ s.base = ∅} where
  toFun s := (s.1.base, ⟨{s.1 with base := ∅}, new_base s.2 _, rfl⟩)
  invFun z := ⟨{z.2.1 with base := z.1}, new_base z.2.2.1 _⟩
  left_inv _ := rfl
  right_inv z := by
    refine Prod.ext rfl (Subtype.ext ?_)
    exact Choice.ext rfl rfl z.2.2.2.symm rfl rfl rfl

private theorem free_card (δ : Bits W) :
    Nat.card {s : Choice W // freePart δ s} = 2^(W*W) * offset δ := by
  rw [Nat.card_congr (baseEquiv δ), Nat.card_prod]
  have h : Nat.card (Set (Fin (W*W))) = 2^(W*W) := by
    simp [Nat.card_eq_fintype_card]
  rw [h]
  rfl

def fixedPart (δ : Bits W) (s : Choice W) : Prop :=
  (OK δ s ∧ s.labels.Nonempty) ∧ ¬(s.data.Nonempty ∧ s.priv.Nonempty ∧ s.ctrl.Nonempty)

private def writeRow (δ : Bits W) (t : Fin W) (s : Choice W) : Choice W :=
  {s with ctrl := (fun u : Ctrl W => (u.1,δ t u.1)) '' s.ctrl}

private def recode (δ : Bits W) (s : Choice W) : Choice W :=
  if h : s.data.Nonempty then writeRow δ h.choose s else s

private theorem recode_ok {δ : Bits W} (ε : Bits W) {s : Choice W}
    (h : fixedPart δ s) : fixedPart ε (recode ε s) := by
  obtain ⟨⟨⟨hb,hp,hv,hl,_⟩,hf⟩,hk⟩ := h
  obtain ⟨f,hf⟩ := hf
  unfold recode
  split
  next hd =>
    refine ⟨⟨⟨hb, ?_, ?_, hl, ?_⟩, f, hf⟩, ?_⟩
    · intro i hi u hu
      obtain ⟨v,hv,rfl⟩ := hu
      exact hp i hi v hv
    · intro i hi u hu
      obtain ⟨v,hv,rfl⟩ := hu
      exact (hk ⟨hd,⟨i,hi⟩,v,hv⟩).elim
    · intro t ht u hu
      obtain ⟨v,_,rfl⟩ := hu
      have e := (hl t ht f hf).symm.trans (hl _ hd.choose_spec f hf)
      change ε hd.choose v.1 = ε t v.1
      rw [e]
    · rintro ⟨_,hv,u,hu⟩
      obtain ⟨v,hu,rfl⟩ := hu
      exact hk ⟨hd,hv,v,hu⟩
  next hd =>
    exact ⟨⟨⟨hb,hp,hv,hl,fun t ht => (hd ⟨t,ht⟩).elim⟩,f,hf⟩,hk⟩

private theorem recode_inv {δ : Bits W} (ε : Bits W) {s : Choice W}
    (h : fixedPart δ s) : recode δ (recode ε s) = s := by
  by_cases hd : s.data.Nonempty
  · have he : (recode ε s).data.Nonempty := by
      rw [recode, dif_pos hd]
      exact hd
    rw [recode, dif_pos he]
    have ht : he.choose ∈ s.data := by
      have hh := he.choose_spec
      simpa only [recode, dif_pos hd, writeRow] using hh
    generalize he.choose = t at ht ⊢
    rw [recode, dif_pos hd]
    refine Choice.ext rfl ?_ rfl rfl rfl rfl
    change (fun u : Ctrl W => (u.1, δ t u.1)) ''
      ((fun u : Ctrl W => (u.1, ε hd.choose u.1)) '' s.ctrl) = s.ctrl
    rw [Set.image_image]
    refine Set.image_congr ?_ |>.trans (Set.image_id _)
    intro u hu
    exact Prod.ext rfl (h.1.1.2.2.2.2 t ht u hu).symm
  · rw [show recode ε s = s by rw [recode, dif_neg hd], recode, dif_neg hd]

private def recodeEquiv (δ ε : Bits W) :
    {s : Choice W // fixedPart δ s} ≃ {s : Choice W // fixedPart ε s} where
  toFun s := ⟨recode ε s.1, recode_ok ε s.2⟩
  invFun s := ⟨recode δ s.1, recode_ok δ s.2⟩
  left_inv s := Subtype.ext (recode_inv ε s.2)
  right_inv s := Subtype.ext (recode_inv δ s.2)

def constantPart (W : ℕ) : ℕ :=
  Nat.card {s : Choice W // fixedPart (fun _ _ => false) s}

theorem count_partition (δ : Bits W) :
    count δ =
      Nat.card {s : Choice W // OK δ s ∧ s.labels.Nonempty ∧ s.data.Nonempty ∧
        s.priv.Nonempty ∧ s.ctrl.Nonempty} + constantPart W + 2^(W*W) * offset δ := by
  unfold count
  rw [split_card (OK δ) (fun s => s.labels.Nonempty)]
  rw [split_card (fun s => OK δ s ∧ s.labels.Nonempty)
    (fun s => s.data.Nonempty ∧ s.priv.Nonempty ∧ s.ctrl.Nonempty)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (free_card δ)
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_assoc)
  · exact Nat.card_congr (recodeEquiv δ (fun _ _ => false))

theorem count_le (δ : Bits W) : count δ ≤ 2^(W*W+6*W) := by
  unfold count
  refine (Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective).trans ?_
  rw [← Nat.card_congr (tupleEquiv W)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_set,
    Fintype.card_fin, Ctrl, Fintype.card_prod, Fintype.card_bool, ← pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => (2:ℕ)^k) (by ring))

end
end DC

