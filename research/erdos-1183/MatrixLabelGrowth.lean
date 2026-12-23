import MatrixLabelAggregate

/-!
# Polynomial overhead of the matrix counting estimates

All counting prices other than the displayed Q and F factors have fixed
polynomial growth, uniformly in their resolutions. In particular n early
indices and up to m² future indices cost at most C_s(n+1) log₂ m bits
through three prescribed letters. This statement does not require a
specific choice of scale cutoffs.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

/-- Growth uniform over word lengths k ≤ m². -/
def Poly (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ {m k : ℕ}, 2 ≤ m → k ≤ m^2 → f k ≤ m^C

namespace Poly
variable {f g : ℕ → ℕ}

theorem const (a : ℕ) : Poly (fun _ => a) :=
  ⟨a, fun {_ _} hm _ => (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left hm a)⟩

theorem length : Poly (fun k => k) := ⟨2, fun {_ _} _ h => h⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun k => f k * g k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b, fun {_ _} hm hk => by rw [pow_add]; exact Nat.mul_le_mul (ha hm hk) (hb hm hk)⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun k => f k + g k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1, ?_⟩
  intro m k hm hk
  have hx := (ha hm hk).trans (Nat.pow_le_pow_right (by omega) (by omega : a ≤ a+b))
  have hy := (hb hm hk).trans (Nat.pow_le_pow_right (by omega) (by omega : b ≤ a+b))
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hm)

theorem pow (hf : Poly f) (n : ℕ) : Poly (fun k => f k ^ n) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*n, fun {_ _} hm hk => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha hm hk) n⟩

theorem floor (hf : Poly f) (r : ℕ) : Poly (fun k => floorPrice k (f k) r) :=
  (const (r+1)).mul ((((const 2).mul (length.mul (((const 2).mul hf).add (const 1)))).add
    (const 1)).pow r)

theorem radius_price (s : ℕ) (hf : Poly f) : Poly (fun k => radius s k (f k)) :=
  (((const 2).add length).add (length.pow 2)).add
    ((const s).mul (((const 1).add length).mul hf))

theorem wave (s : ℕ) (hf : Poly f) : Poly (fun k => wavePrice s k k (f k)) :=
  (radius_price s hf).floor _

theorem layout (s : ℕ) : Poly (fun k => layoutPrice s k k) := by
  have p := (length.add (const 1)).floor 2
  have e := (length.add (const 2)).floor 3
  have w := (((const 2).mul length).add (const 3)).floor 2
  exact p.mul (((e.pow s).pow s).mul (((const 4).mul (e.pow s)).mul ((w.pow s).pow s)))

theorem triple (s : ℕ) : Poly (fun k => triplePrice s k k (k+2)) := by
  have L := ((const 1).add length).add (length.pow 2)
  have R := radius_price s (length.add (const 2))
  have a := ((const 2).mul L).add (const 1)
  have b := ((const 2).mul R).add (const 1)
  exact ((a.mul b).pow 3).mul (wave s (length.add (const 2)))

theorem repeat_row (s : ℕ) : Poly (fun k => repeatedRowPrice s k k (k+2)) := by
  have E := ((const 3).mul length).mul (length.add (const 2))
  have R := ((const 2).mul (radius_price s E)).add (const 1)
  exact ((length.pow s).mul (length.pow s)).mul ((length.mul (R.pow 2)).mul (wave s E))

theorem three (s : ℕ) : Poly (threePrice s) :=
  (layout s).mul ((length.pow s).mul ((triple s).pow s))

theorem future (s : ℕ) : Poly (fun k => futurePrice s k + 1) :=
  (((const 1).floor 2).mul (const (tipPrice s * tipPrice s))).add (const 1)

end Poly

/-- Price of the full three-position cover, with at most b early and m²
future indices. The exponent constant depends only on the matrix dimension. -/
theorem aggregate_price (s : ℕ) :
    ∃ C : ℕ, ∀ {k m b n u : ℕ}, 2 ≤ m → k ≤ m^2 → n ≤ b → u ≤ m^2 →
      (threePrice s k)^n * ((u+1) * (futurePrice s k+1)) ≤ m^(C * (b+1)) := by
  obtain ⟨A,hA⟩ := Poly.three s
  obtain ⟨D,hD⟩ := Poly.future s
  obtain ⟨H,hH⟩ := Poly.length.add (Poly.const 1)
  refine ⟨A + (H+D), ?_⟩
  intro k m b n u hm hk hn hu
  have h₁ := Nat.pow_le_pow_left (hA hm hk) n
  have h₂ := Nat.mul_le_mul (hH hm hu) (hD hm hk)
  apply (Nat.mul_le_mul h₁ h₂).trans
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))

#print axioms Poly.repeat_row
#print axioms aggregate_price

end
end MatrixLabel
