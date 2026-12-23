import MatrixLabelRowTest

/-!
# Complete test list at a matrix scale

There are three usable tests. The constant omits the scale, the x test
fixes one rounded coordinate vector, and a paired test adds the two
separated row observations. A description with a nonseparated pair is
interpreted as an x test. Every resulting value is a nonnegative real.
The list is fixed before any frequencies are sampled.
-/

set_option autoImplicit false

universe u
namespace MatrixLabel.Fourier
open Finset
open scoped Classical
noncomputable section

/-- A real lower bound which also asserts reality of the complex value. -/
def Major (v : ℂ) (r : ℝ) : Prop := ∃ t : ℝ, v = t ∧ r ≤ t

namespace Major
variable {v w : ℂ} {r t : ℝ}

theorem re (h : Major v r) : r ≤ v.re := by
  obtain ⟨x,rfl,h⟩ := h
  exact h

theorem mul (h : Major v r) (k : Major w t) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Major (v*w) (r*t) := by
  obtain ⟨x,rfl,h⟩ := h
  obtain ⟨y,rfl,k⟩ := k
  exact ⟨x*y,(Complex.ofReal_mul _ _).symm,mul_le_mul h k ht (hr.trans h)⟩

theorem zero_mul (h : Major v 0) (k : Major w 0) : Major (v*w) 0 := by
  simpa only [mul_zero] using h.mul k le_rfl le_rfl

theorem one_mul (h : Major v 1) (k : Major w 1) : Major (v*w) 1 := by
  simpa only [_root_.one_mul] using h.mul k zero_le_one zero_le_one

theorem prod_zero {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (h : ∀ i, Major (v i) 0) : Major (∏ i, v i) 0 := by
  choose x hv hx using h
  exact ⟨∏ i, x i,by simp only [Complex.ofReal_prod,hv],prod_nonneg fun i _ => hx i⟩

theorem prod_one {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (h : ∀ i, Major (v i) 1) : Major (∏ i, v i) 1 := by
  choose x hv hx using h
  exact ⟨∏ i, x i,by simp only [Complex.ofReal_prod,hv],prod_at_least_one x hx⟩

end Major

abbrev Coord (σ : Type u) := σ ⊕ σ × σ
abbrev RowData (σ : Type u) (S : Scale) :=
  (σ → Fin S.Q) × (σ → Fin S.F) × (σ → Fin S.F)
abbrev Ticket (σ : Type u) (S : Scale) :=
  Option ((σ → Fin S.Q) × (σ → Fin 2) × Option (RowData σ S))

variable {σ : Type u} (S : Scale)

def resolution : Coord σ → ℕ := Sum.elim (fun _ => S.Q) (fun _ => S.P)

def xCenter (w : σ → Fin S.Q) (b : σ → Fin 2) (l : σ) : ℝ :=
  (((((w l).val:ℤ) + (b l).val) % (S.Q:ℤ) : ℤ):ℝ) / S.Q

def feeX (s : ℕ) : ℝ := (weight / S.Q)^s
def feeY (s : ℕ) : ℝ := (2*weight^(s+2)/(S.F:ℝ)^2)^s
def rowMass (s m : ℕ) : ℝ := weight^2 * (6*weight*((m:ℝ)+2))^s
def testMass (s m : ℕ) : ℝ := weight^s * (rowMass s m)^s

theorem rowMass_one (s m : ℕ) : 1 ≤ rowMass s m := by
  have hw := weight_one
  have h₁ : 1 ≤ 6*weight := by linarith
  have h₂ : 1 ≤ (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h₁ h₂))

theorem testMass_one (s m : ℕ) : 1 ≤ testMass s m :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ weight_one) (one_le_pow₀ (rowMass_one _ _))

variable [Fintype σ] [DecidableEq σ]
variable (w : σ → Fin S.Q) (b : σ → Fin 2) (r : RowData σ S)

def xTest : Test.{u,u} (Coord σ) :=
  (box S.Q (xCenter S w b)).direct (Test.unity (σ × σ))

def rows (a : σ) : Test.{u,u} σ :=
  rowTest S (point w) (point r.1) ((r.2.1 a).val/(S.F:ℝ)) ((r.2.2 a).val/(S.F:ℝ))

def pairTest : Test.{u,u} (Coord σ) :=
  (box S.Q (xCenter S w b)).direct (Test.blocks (rows S w r))

def ticket : Ticket σ S → Test.{u,u} (Coord σ) × ℝ
  | none => (Test.unity _, 1)
  | some (a,e,none) => (xTest S a e, feeX S (Fintype.card σ))
  | some (a,e,some p) =>
    if Separated S (point a) (point p.1)
    then (pairTest S a e p, feeX S (Fintype.card σ) * feeY S (Fintype.card σ))
    else (xTest S a e, feeX S (Fintype.card σ))

theorem ticket_cases (p : Ticket σ S)
    (H : Test.{u,u} (Coord σ) → ℝ → Prop)
    (h₁ : H (Test.unity _) 1)
    (hx : ∀ w b, H (xTest S w b) (feeX S (Fintype.card σ)))
    (hy : ∀ (w : σ → Fin S.Q) (b : σ → Fin 2) (r : RowData σ S),
      Separated S (point w) (point r.1) →
        H (pairTest S w b r) (feeX S (Fintype.card σ) * feeY S (Fintype.card σ))) :
    H (ticket S p).1 (ticket S p).2 := by
  rcases p with _|⟨w,b,_|r⟩
  · exact h₁
  · exact hx w b
  · rw [ticket]
    split
    · exact hy w b r ‹_›
    · exact hx w b

theorem ticket_degree (p : Ticket σ S) : (ticket S p).1.Degree (resolution S) := by
  apply ticket_cases S p (fun A _ => A.Degree (resolution S))
  · apply Test.unity_degree
    rintro (i|i)
    · exact S.qpos
    · exact S.ppos
  · exact fun w b => Test.direct_degree _ _
      (box_degree _ _) (Test.unity_degree (fun _ => S.ppos))
  · exact fun w b r _ => Test.direct_degree _ _ (box_degree _ _)
      (Test.blocks_degree (rows S w r) (R := fun _ _ => S.P)
        (fun _ => interpolate_degree _))

theorem ticket_pos (p : Ticket σ S) : 0 < (ticket S p).2 := by
  have hw := weight_pos
  have hq := S.qpos
  have hf := S.fpos
  apply ticket_cases S p (fun _ M => 0 < M)
  · exact zero_lt_one
  · intro _ _
    unfold feeX
    positivity
  · intro _ _ _ _
    unfold feeX feeY
    positivity

private theorem norm_x_mean : ‖(box S.Q (xCenter S w b)).mean‖ = feeX S (Fintype.card σ) := by
  have hw := weight_pos
  rw [box_mean S.qpos,norm_pow,Complex.norm_of_nonneg (by positivity)]
  rfl

theorem ticket_mean (hF : S.F^4 ≤ S.P) (p : Ticket σ S) :
    ‖(ticket S p).1.mean‖ ≤ (ticket S p).2 := by
  apply ticket_cases S p (fun A M => ‖A.mean‖ ≤ M)
  · simp
  · intro w b
    rw [xTest,Test.direct_mean,Test.unity_mean,mul_one,norm_x_mean]
  intro w b r h
  rw [pairTest,Test.direct_mean,norm_mul]
  apply mul_le_mul (norm_x_mean S w b).le _ (norm_nonneg _)
    ((norm_nonneg _).trans_eq (norm_x_mean S w b))
  rw [Test.blocks_mean,norm_prod]
  have h₁ : ∏ a, ‖(rows S w r a).mean‖ ≤
      ∏ _ : σ, 2*weight^(Fintype.card σ+2)/(S.F:ℝ)^2 :=
    prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => rowTest_mean S _ _ _ _ h hF)
  simpa only [prod_const,card_univ,feeY] using h₁

theorem ticket_mass {m : ℕ} (hm : S.P ≤ 2^m) (p : Ticket σ S) :
    (ticket S p).1.mass ≤ testMass (Fintype.card σ) m := by
  have hw := weight_pos
  apply ticket_cases S p (fun A _ => A.mass ≤ testMass (Fintype.card σ) m)
  · rw [Test.unity_mass]
    exact testMass_one _ _
  · intro w b
    rw [xTest,Test.direct_mass,Test.unity_mass,mul_one,box_mass S.qpos,testMass]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (rowMass_one _ _))

  intro w b r _
  rw [pairTest,Test.direct_mass,box_mass S.qpos,Test.blocks_mass,testMass]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : ∏ a, (rows S w r a).mass ≤ ∏ _ : σ, rowMass (Fintype.card σ) m :=
    prod_le_prod (fun _ _ => Test.mass_nonneg _) (fun _ _ => rowTest_mass S _ _ _ _ hm)
  simpa only [prod_const,card_univ] using h

theorem ticket_nonneg (p : Ticket σ S) (θ : Coord σ → ℝ) :
    Major ((ticket S p).1.value θ) 0 := by
  have hx (w : σ → Fin S.Q) (b : σ → Fin 2) :
      Major ((box S.Q (xCenter S w b)).value (fun l => θ (.inl l))) 0 :=
    ⟨_,box_value _ _ _,prod_nonneg fun _ _ => kernel_nonneg _ _⟩
  apply ticket_cases S p (fun A _ => Major (A.value θ) 0)
  · rw [Test.unity_value]
    exact ⟨1,by simp,zero_le_one⟩
  · intro w b
    rw [xTest,Test.direct_value,Test.unity_value,mul_one]
    exact hx w b
  intro w b r _
  rw [pairTest,Test.direct_value,Test.blocks_value]
  apply (hx w b).zero_mul
  apply Major.prod_zero
  intro a
  unfold rows rowTest
  exact ⟨_,interpolate_value _ _,interpolant_nonneg _ (rowWeight_nonneg _ _ _ _ _) _⟩

#print axioms ticket_degree
#print axioms ticket_mean
#print axioms ticket_mass
#print axioms ticket_nonneg

end
end MatrixLabel.Fourier

/-!
# A covering test for each observation

A ticket is chosen from the predetermined finite list using the nearest
centers for the unrounded phases. Every sampled word is covered by its
own ticket, including at ties. With fixed step and frequencies, the cost
of selecting the ticket from the prescribed data is bounded by a constant
depending only on the dimension.
-/

set_option autoImplicit false

namespace MatrixLabel
open Fourier Finset
open scoped Classical
noncomputable section

inductive Use where
  | skip
  | single
  | paired
  deriving DecidableEq

def Use.fee (S : Scale) (s : ℕ) : Use → ℝ :=
  Use.rec (motive := fun _ => ℝ) 1 (feeX S s) (feeX S s * feeY S s)

def rowChoices (s : ℕ) : ℕ := (45^s * 5)^s
def Use.count (s : ℕ) : Use → ℕ :=
  Use.rec (motive := fun _ => ℕ) 1 (2^s) (2^s * (rowChoices s * rowChoices s))

namespace Sample
variable {σ : Type u} (M : Sample σ) (S : Scale) (i j : ℤ)

def arg : Coord σ → ℝ :=
  Sum.elim (fun l => M.grid.raw (M.xi l) i / S.Q)
    (fun p => M.grid.raw (M.zeta p.1 p.2) i / S.P)

def wx (l : σ) := residueFin S.qpos (M.x S i l)

def xb (l : σ) := M.grid.bit (M.xi l) i

theorem point_wx : point (M.wx S i) = M.x S i := by
  funext l
  rw [point,wx,residueFin_val]
  exact Int.emod_eq_of_lt (M.x_range S i l).1 (M.x_range S i l).2

variable [Fintype σ]

def details : RowData σ S := (M.wx S j,M.rowCenter S i i,M.rowCenter S i j)

def code : Use → Ticket σ S
  | .skip => none
  | .single => some (M.wx S i,M.xb i,none)
  | .paired => some (M.wx S i,M.xb i,some (M.details S i j))

variable [DecidableEq σ]

theorem code_fee (u : Use)
    (h : u = .paired → Separated S (M.x S i) (M.x S j)) :
    (ticket S (M.code S i j u)).2 = Use.fee S (Fintype.card σ) u := by
  cases u with
  | skip => rfl
  | single => rfl
  | paired =>
    have he : Separated S (point (M.wx S i)) (point (M.details S i j).1) := by
      simp only [details,point_wx]
      exact h rfl
    rw [code,ticket,if_pos he]
    rfl

theorem box_lower (hv : M.Valid) :
    Major ((box S.Q (xCenter S (M.wx S i) (M.xb i))).value
      (fun l => M.arg S i (.inl l))) 1 := by
  refine ⟨_,box_value _ _ _,prod_at_least_one _ ?_⟩
  intro l
  have h : (((M.wx S i l).val:ℤ) + (M.xb i l).val) % (S.Q:ℤ) =
      ⌊(S.Q:ℝ)*M.arg S i (.inl l)+1/2⌋ % (S.Q:ℤ) := by
    have hq : (S.Q:ℝ) ≠ 0 := by exact_mod_cast S.qpos.ne'
    have hw : ((M.wx S i l).val:ℤ) = M.x S i l := congrFun (M.point_wx S i) l
    rw [hw,arg,Sum.elim_inl,mul_div_cancel₀ _ hq]
    exact M.grid.bit_center _ _ _ (hv.xi_bound l)
  exact nearest_cell S.qpos _ h

omit [DecidableEq σ] in
private theorem center_lower (a : σ) :
    1 ≤ kernel S.F ((dot (point (M.baseRow S i a)) (point (M.wx S j)):ℝ)/S.Q -
      (M.rowCenter S i j a).val/(S.F:ℝ)) := by
  rw [point_wx]
  let v := dot (point (M.baseRow S i a)) (M.x S j)
  have he : ((M.rowCenter S i j a).val:ℤ) =
      ⌊(S.F:ℝ)*((v:ℝ)/S.Q)+1/2⌋ % (S.F:ℤ) := by
    rw [rowCenter,centerBin,residueFin_val]
    have hu : units S.F S.Q v = S.F*((v:ℝ)/S.Q) := by unfold units; ring
    exact congrArg (fun x : ℝ => ⌊x+1/2⌋ % (S.F:ℤ)) hu
  simpa only [Int.cast_natCast] using nearest_cell S.fpos _ he

theorem rows_lower (a : σ) :
    Major ((rows S (M.wx S i) (M.details S i j) a).value
      (fun l => M.arg S i (.inr (a,l)))) 1 := by
  unfold rows rowTest
  refine ⟨_,interpolate_value _ _,?_⟩
  apply (rowWeight_lower S _ _ _ _ (M.baseRow S i a)
    (M.center_lower S i i a) (M.center_lower S i j a)).trans
  apply interpolant_lower _ S.ppos (rowWeight_nonneg _ _ _ _ _) _ _
  intro l
  have hp : (S.P:ℝ) ≠ 0 := by exact_mod_cast S.ppos.ne'
  rw [baseRow,residueFin_val,arg,Sum.elim_inr,mul_div_cancel₀ _ hp]

theorem code_lower (hv : M.Valid) (u : Use) :
    Major ((ticket S (M.code S i j u)).1.value (M.arg S i)) 1 := by
  have hx : Major ((xTest S (M.wx S i) (M.xb i)).value (M.arg S i)) 1 := by
    rw [xTest,Test.direct_value,Test.unity_value,mul_one]
    exact M.box_lower S i hv
  cases u with
  | skip =>
    rw [code,ticket]
    exact ⟨1,by simp,le_rfl⟩
  | single => exact hx
  | paired =>
    rw [code,ticket]
    split
    · simp only [pairTest,Test.direct_value,Test.blocks_value]
      exact (M.box_lower S i hv).one_mul (Major.prod_one (M.rows_lower S i j))
    · exact hx

omit [DecidableEq σ] in
private theorem wx_cost {W : Sample σ → Prop} (X : σ → ℤ)
    (hx : ∀ M, W M → M.x S i = X) :
    Cost W (fun M => (M.wx S i,M.xb i)) (2^Fintype.card σ) := by
  have h : Cost W (fun M => M.xb i) (2^Fintype.card σ) :=
    Cost.power fun _ => ⟨univ,by simp,fun _ _ => mem_univ _⟩
  apply h.determines
  intro A ha B hb he
  have hx' : A.wx S i = B.wx S i := by
    funext l
    rw [wx,wx,hx A ha,hx B hb]
  rw [hx',he]

omit [DecidableEq σ] in
theorem code_cost {W : Sample σ → Prop} (u : Use)
    (hvalid : ∀ M, W M → M.Valid)
    (hfixed : ∀ M, W M → ∀ N, W N → M.grid.d = N.grid.d ∧ M.zeta = N.zeta)
    (hx : u ≠ .skip → ∀ M, W M → ∀ N, W N → M.x S i = N.x S i)
    (hp : u = .paired → ∀ M, W M → ∀ N, W N →
      M.z S i = N.z S i ∧ M.x S j = N.x S j ∧ M.z S j = N.z S j) :
    Cost W (fun M => M.code S i j u) (Use.count (Fintype.card σ) u) := by
  by_cases h : ∃ M, W M
  · obtain ⟨M,hM⟩ := h
    cases u with
    | skip => exact Cost.single (fun _ _ _ _ => rfl)
    | single =>
      apply (wx_cost S i (M.x S i) (W := W) (fun N hn => hx (by decide) N hn M hM)).determines
      intro A _ B _ he
      obtain ⟨hw,hb⟩ := Prod.mk.inj he
      rw [code,code,hw,hb]
    | paired =>
      have h₁ := wx_cost S i (M.x S i) (W := W)
        (fun N hn => hx (by decide) N hn M hM)
      have h₂ := rowCenter_cost S i i hvalid hfixed (M.x S i) (M.z S i)
        (fun N hn => hx (by decide) N hn M hM) (fun N hn => (hp rfl N hn M hM).1)
      have h₃ := rowCenter_cost S i j hvalid hfixed (M.x S j) (M.z S j)
        (fun N hn => (hp rfl N hn M hM).2.1) (fun N hn => (hp rfl N hn M hM).2.2)

      apply (h₁.pair (h₂.pair h₃)).determines
      intro A ha B hb he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      obtain ⟨hw,he₃⟩ := Prod.mk.inj he₁
      obtain ⟨ha',hb'⟩ := Prod.mk.inj he₂
      have hx' : A.wx S j = B.wx S j := by
        funext l
        rw [wx,wx,(hp rfl A ha B hb).2.1]
      rw [code,code,hw,he₃,details,details,hx',ha',hb']
  · exact ⟨∅,by simp,fun M hM => (h ⟨M,hM⟩).elim⟩

end Sample

#print axioms Sample.code_cost
#print axioms Sample.code_lower
#print axioms Sample.code_fee

end
end MatrixLabel

