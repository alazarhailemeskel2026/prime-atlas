import DCBase

/-!
When all four of the label, data, private and control sets are nonempty,
the choice singles out one cell of the array. It must be a cell containing
a one. Its number of realizations is the place value of the cell.
-/
namespace DC
namespace Cell

variable {W : ℕ}

/-- An arbitrary subset of the first k points of an n-element list. -/
private abbrev Segment (n k : ℕ) := {s : Set (Fin n) // ∀ b ∈ s, b.val < k}

private theorem segment_card {n k : ℕ} (h : k ≤ n) :
    Nat.card (Segment n k) = 2^k := by
  let e : Fin k → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have inj : Function.Injective e := fun _ _ he =>
    Fin.ext (congrArg (fun i : Fin n => i.val) he)
  let f : Set (Fin k) → Segment n k := fun s =>
    ⟨e '' s, by
      rintro _ ⟨b, _, rfl⟩
      exact b.isLt⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t hst
      exact Set.image_injective.mpr inj (congrArg Subtype.val hst)
    · intro s
      refine ⟨e ⁻¹' s.val, Subtype.ext ?_⟩
      change e '' (e ⁻¹' s.val) = s.val
      apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
      intro b hb
      let i : Fin k := ⟨b.val,s.property b hb⟩
      exact ⟨i,hb,rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card,
    Fintype.card_set, Fintype.card_fin]

private abbrev Special (δ : Bits W) :=
  {s : Choice W // OK δ s ∧ s.labels.Nonempty ∧ s.data.Nonempty ∧
    s.priv.Nonempty ∧ s.ctrl.Nonempty}

private abbrev Fiber (δ : Bits W) (t j : Fin W) :=
  {_p : Segment (W*W) (W*t.val) × Segment W j.val // δ t j = true}

private abbrev Cells (δ : Bits W) := Σ t, Σ j, Fiber δ t j

variable {δ : Bits W}

/-- A selected one determines all entries except the two initial segments. -/
private def assemble (z : Cells δ) : Special δ :=
  let t := z.1
  let j := z.2.1
  let p := z.2.2
  ⟨⟨{t}, {(j,true)}, p.val.1.val, p.val.2.val, {j}, {t}⟩, by
    refine ⟨⟨?_,?_,?_,?_,?_⟩, ⟨t,rfl⟩, ⟨t,rfl⟩, ⟨j,rfl⟩, ⟨(j,true),rfl⟩⟩
    · intro b hb x hx
      change x = t at hx
      subst x
      exact p.val.1.property b hb
    · intro i hi u hu
      change u = (j,true) at hu
      subst u
      exact p.val.2.property i hi
    · intro i hi u hu
      change i = j at hi
      subst i
      exact hu
    · intro i hi x hx
      change i = t at hi
      subst i
      exact hx
    · intro i hi u hu
      change i = t at hi
      change u = (j,true) at hu
      subst i u
      exact p.property.symm⟩

private theorem assemble_injective : Function.Injective (assemble (δ := δ)) := by
  rintro ⟨t,j,p⟩ ⟨t',j',p'⟩ h
  have ht : t = t' := Set.singleton_injective (congrArg (fun s => s.val.labels) h)
  have hj : j = j' := Set.singleton_injective (congrArg (fun s => s.val.priv) h)
  subst t' j'
  have hp : p = p' := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun s => s.val.base) h)
    · exact Subtype.ext (congrArg (fun s => s.val.pref) h)
  subst p'
  rfl

private theorem assemble_surjective : Function.Surjective (assemble (δ := δ)) := by
  rintro ⟨s,⟨hb,hp,hv,hl,hd⟩,⟨x,hx⟩,⟨t,ht⟩,⟨j,hj⟩,⟨u,hu⟩⟩
  have hx' := hl t ht x hx
  have hu' := hv j hj u hu
  subst x u
  let b : Segment (W*W) (W*t.val) := ⟨s.base, fun z hz => hb z hz t hx⟩
  let p : Segment W j.val := ⟨s.pref, fun z hz => hp z hz (j,true) hu⟩
  have hδ : δ t j = true := (hd t ht (j,true) hu).symm
  refine ⟨⟨t,j,⟨(b,p),hδ⟩⟩,Subtype.ext ?_⟩
  refine Choice.ext ?_ ?_ rfl rfl ?_ ?_
  · exact (Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hl t ht⟩).symm
  · exact (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, hv j hj⟩).symm
  · exact (Set.eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun i hi => congrArg Prod.fst (hv i hi (j,true) hu).symm⟩).symm
  · exact (Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht,fun y hy => (hl y hy t hx).symm⟩).symm

private theorem fiber_card (δ : Bits W) (t j : Fin W) :
    Nat.card (Fiber δ t j) = if δ t j then 2^(W*t.val+j.val) else 0 := by
  by_cases h : δ t j = true
  · rw [if_pos h]
    unfold Fiber
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => h)), Nat.card_prod,
      segment_card (Nat.mul_le_mul_left W t.isLt.le), segment_card j.isLt.le, pow_add]
  · rw [if_neg h]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun z => h z.property⟩)

end Cell

/-- Sum the disjoint contributions over the cells with bit value one. -/
theorem special_count {W : ℕ} (δ : Bits W) :
    Nat.card {s : Choice W // OK δ s ∧ s.labels.Nonempty ∧ s.data.Nonempty ∧
      s.priv.Nonempty ∧ s.ctrl.Nonempty} = val δ := by
  change Nat.card (Cell.Special δ) = _
  rw [← Nat.card_eq_of_bijective Cell.assemble
    ⟨Cell.assemble_injective, Cell.assemble_surjective⟩]
  unfold Cell.Cells val
  classical
  letI (t j : Fin W) : Fintype (Cell.Fiber δ t j) := by
    unfold Cell.Fiber Cell.Segment
    infer_instance
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => Cell.fiber_card δ t j)

end DC

