import MatrixLabelRows

/-!
# Repeated matrix letters

A repeated x gives r h = Q w + δ with small δ. Clearing the denominator r
replaces the quadratic by a linear wave whose known offset depends on the
two hidden rows only modulo r. The repeated z then restricts this linear
coefficient. The anchor and the repeated positions may be disjoint.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

variable {α σ ι : Type*} {U : α → Prop} {r T E : ℕ}

/-- Dilation in bin units. -/
def Scale.stretch (S : Scale) (r : ℕ) (hr : 0 < r) : Scale where
  Q := r*S.Q
  P := S.P
  F := S.F
  qpos := Nat.mul_pos hr S.qpos
  ppos := S.ppos
  fpos := S.fpos
  product := S.product.trans (Nat.le_mul_of_pos_left S.Q hr)

def repeatedRowPrice (s k T E : ℕ) : ℕ :=
  (T^s * T^s) * repeatPrice s k T (3*T*E)

namespace Track
variable [Fintype σ] (A : Track ι σ) (S : Scale)

/-- The shifted data use the two row residues u,v and a known lift w. -/
def shifted (r : ℕ) (u v w δ : σ → ℤ) : Track ι σ where
  J := A.J
  D i := (r : ℤ) * A.D i + A.J i * S.Q * dot (advance u v (A.J i)) w
  e i l := (r : ℤ) * A.e i l + A.J i * δ l
  x := A.x
  h := A.h

def linearBins (r : ℕ) (R : Row σ) : Bins :=
  ((r : ℤ)*dot R.y A.x, (r : ℤ)*dot R.v A.x, 0)

theorem shifted_eq (hr : 0 < r) (R : Row σ) (u v w δ : σ → ℤ)
    (hw : ∀ l, (r : ℤ)*A.h l = S.Q*w l + δ l)
    (hu : mods R.y r = u) (hv : mods R.v r = v) (i : ι) :
    ((A.shifted S r u v w δ).form (S.stretch r hr)).out i
      (R.wave (S.stretch r hr) (A.linearBins r R)) S.F = A.word S R i := by
  subst u v
  change ((A.shifted S r _ _ w δ).form (S.stretch r hr)).out i
      (R.wave (S.stretch r hr) (A.linearBins r R)) (S.stretch r hr).F = _
  rw [Track.out_eq,word,← bin_scale S.F S.Q hr]
  simp only [Scale.stretch,shifted,linearBins,mul_zero,add_zero]
  apply bin_congr _ (Nat.mul_pos hr S.qpos)
  rw [Int.natCast_mul]
  exact (phase_repeat _ _ _ _ _ _ _ _ _ hw).symm

theorem shifted_bound (hJ : ∀ i, |A.J i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (ht : r ≤ T) (u v w δ : σ → ℤ)
    (hd : ∀ l, |δ l| ≤ 2 * (E : ℤ)) (i : ι) (l : σ) :
    |(A.shifted S r u v w δ).e i l| ≤ ((3*T*E : ℕ) : ℤ) := by
  simp only [shifted]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r : 0 ≤ (r : ℤ))]
  have hu := mul_le_mul (show (r : ℤ) ≤ T by exact_mod_cast ht)
    (hE i l) (abs_nonneg _) (Nat.cast_nonneg _)
  have hv := mul_le_mul (hJ i) (hd l) (abs_nonneg _) (Nat.cast_nonneg _)
  push_cast
  linarith

variable [Fintype ι] (rows : α → Row σ)

/-- Local polynomial cost through an arbitrary anchor and with an arbitrary
repeated pair. The constant coefficient comes from the anchor only. -/
theorem repeated_cost (hJ : ∀ i, |A.J i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (hv : ∀ a, U a → (rows a).Valid S)
    (c : ℤ) (hc : ∀ a, U a → bin S.F S.Q (dot (rows a).y A.x) = c)
    (i j : ι) (hr : 0 < r) (ht : r ≤ T) (hj : A.J j = A.J i + r)
    (w δ : σ → ℤ) (hw : ∀ l, (r : ℤ)*A.h l = S.Q*w l + δ l)
    (hd : ∀ l, |δ l| ≤ 2 * (E : ℤ))
    (he : ∀ a, U a → A.word S (rows a) i = A.word S (rows a) j) :
    Cost U (fun a => A.word S (rows a))
      (repeatedRowPrice (Fintype.card σ) (Fintype.card ι) T E) := by
  have hy : Cost U (fun a => mods (rows a).y r) (T ^ Fintype.card σ) :=
    Cost.power fun l => (Cost.modulo (fun a => (rows a).y l) hr).bound ht
  have hz : Cost U (fun a => mods (rows a).v r) (T ^ Fintype.card σ) :=
    Cost.power fun l => (Cost.modulo (fun a => (rows a).v l) hr).bound ht
  apply (hy.pair hz).branch
  intro b
  let P (a : α) := U a ∧ (mods (rows a).y r,mods (rows a).v r) = b
  let S' := S.stretch r hr
  let B := (A.shifted S r b.1 b.2 w δ).form S'
  let W (a : α) := (rows a).wave S' (A.linearBins r (rows a))
  have hvalid (a : α) (ha : P a) : BoundedWave S.F (W a) := by
    apply Row.wave_bounded S'
    exact ⟨(hv a ha.1).y,(hv a ha.1).v⟩
  have hzero (a : α) (_ : P a) : (bins (W a)).2.2 = 0 := by
    simp [W,bins,Row.wave,linearBins,units]
  have hconstant (a : α) (ha : P a) : (bins (W a)).1 = c := by
    rw [show W a = (rows a).wave S' (A.linearBins r (rows a)) by rfl,
      Row.wave_anchor]
    exact (bin_scale _ _ hr _).trans (hc a ha.1)
  have hid (a : α) (ha : P a) (t : ι) :
      B.out t (W a) S.F = A.word S (rows a) t :=
    A.shifted_eq S hr _ _ _ _ _ hw (congrArg Prod.fst ha.2) (congrArg Prod.snd ha.2) t
  have hrpt (a : α) (ha : P a) : B.out i (W a) S.F = B.out j (W a) S.F := by
    rw [hid a ha,hid a ha,he a ha.1]
  have h := B.repeat_cost (P := P) W S.fpos hJ
    (A.shifted_bound S hJ hE ht b.1 b.2 w δ hd) hvalid c hconstant hzero i j hr ht hj hrpt
  exact h.replace fun a ha => funext (hid a ha)

end Track
#print axioms Track.shifted_eq
#print axioms Track.repeated_cost

end
end MatrixLabel
