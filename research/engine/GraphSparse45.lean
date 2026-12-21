import Init

/-!
Direct count of the row signatures of all neighborhood unions for the
specific 22-by-23 graph. A signature records the 17 freely selectable
coordinates as bits, together with a 5-bit mask for the base and tag.
The method branches over free membership bits. At each stage only eight
subsets of the tagged columns can still be available.
-/

set_option maxRecDepth 1800
set_option maxHeartbeats 1400000
namespace Atlas45

def rows : List Nat := [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

def active (s : Nat) : List Nat :=
  [5,10,12] ++
  (if s.testBit 0 then [4169472] else []) ++
  (if s.testBit 1 then [2121857] else []) ++
  (if s.testBit 2 then [4186234] else [])

def singles (rs : List Nat) : List Nat := rs.map fun i => 2^i
def columns := active 7 ++ singles rows

def allow (i : Nat) : Nat :=
  (if Nat.testBit 4169472 i then 0 else 1) +
  (if Nat.testBit 2121857 i then 0 else 2) +
  (if Nat.testBit 4186234 i then 0 else 4)

def baseTag (x : Nat) : Nat := x % 16 + (if x.testBit 21 then 16 else 0)

def unions : List Nat → List Nat
  | [] => [0]
  | x::xs => let u := unions xs; u ++ u.map (x ||| ·)

theorem unions_cons (x : Nat) (xs : List Nat) (v : Nat) :
    v ∈ unions (x::xs) ↔ v ∈ unions xs ∨ ∃ w ∈ unions xs, x ||| w = v := by
  simp only [unions, List.mem_append, List.mem_map]

theorem filter_unions (i v : Nat) (xs : List Nat) :
    v ∈ unions (xs.filter (fun x => !(x.testBit i))) ↔
    v ∈ unions xs ∧ v.testBit i = false := by
  induction xs generalizing v with
  | nil => simp [unions]; rintro rfl; simp
  | cons x xs ih =>
    rw [List.filter_cons, unions_cons]
    by_cases h : x.testBit i = true
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · exact fun ⟨hm,he⟩ => ⟨Or.inl hm,he⟩
      · rintro ⟨hm | ⟨w,_,rfl⟩,he⟩
        · exact ⟨hm,he⟩
        · simp [Nat.testBit_or,h] at he
    · have hf : x.testBit i = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.not_false, ↓reduceIte, unions_cons, ih]
      constructor
      · rintro (hm|⟨w,hw,rfl⟩)
        · exact ⟨Or.inl hm.1,hm.2⟩
        · obtain ⟨hm,he⟩ := hw
          exact ⟨Or.inr ⟨w,hm,rfl⟩,by simp [Nat.testBit_or,hf,he]⟩
      · rintro ⟨hm | ⟨w,hw,rfl⟩,he⟩
        · exact Or.inl ⟨hm,he⟩
        · exact Or.inr ⟨w,⟨hw,by simpa [Nat.testBit_or,hf] using he⟩,rfl⟩

theorem activation (i s : Nat) (hi : i ∈ rows) (hs : s < 8) :
    active (s &&& allow i) = (active s).filter (fun x => !(x.testBit i)) := by
  have tbl : rows.all (fun j => (List.range 8).all (fun f =>
      active (f &&& allow j) == (active f).filter (fun x => !(x.testBit j)))) = true := by
    decide +kernel
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp tbl i hi) s (List.mem_range.mpr hs))

def tails (s : Nat) : List Nat :=
  (List.range 32).filter (fun b => (unions (active s)).any (fun v => baseTag v == b))

theorem mem_tails (s b : Nat) :
    b ∈ tails s ↔ ∃ v ∈ unions (active s), baseTag v = b := by
  simp only [tails, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
  apply and_iff_right_of_imp
  rintro ⟨v,_,rfl⟩
  unfold baseTag
  split <;> omega

abbrev Signature := List Bool × Nat

def prepend (b : Bool) (t : Signature) : Signature := (b::t.1,t.2)

def outputs : List Nat → Nat → List Signature
  | [],s => (tails s).map fun b => ([],b)
  | i::rs,s => (outputs rs (s &&& allow i)).map (prepend false) ++
               (outputs rs s).map (prepend true)

theorem mapped_unique {α β : Type} {xs : List α} (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) (h : xs.Nodup) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun x y hne he => hne (hf x y he)) h

theorem unique (rs : List Nat) (s : Nat) : (outputs rs s).Nodup := by
  induction rs generalizing s with
  | nil =>
    unfold outputs
    apply mapped_unique _ (by simp)
    exact List.Pairwise.filter _ List.nodup_range
  | cons i rs ih =>
    rw [outputs, List.nodup_append]
    have hp : ∀ b x y, prepend b x = prepend b y → x = y := by
      rintro b ⟨a,c⟩ ⟨d,e⟩
      simp [prepend]
    refine ⟨mapped_unique _ (hp _) (ih _),mapped_unique _ (hp _) (ih _),?_⟩
    intro u hu v hv
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
    simp [prepend]

def fits : List Nat → List Bool → Nat → Prop
  | [], [], _ => True
  | i::rs, b::ys, v => (b = true ∨ v.testBit i = false) ∧ fits rs ys v
  | _, _, _ => False

theorem output_spec (rs : List Nat) (ys : List Bool) (s b : Nat)
    (hr : ∀ i ∈ rs, i ∈ rows) (hs : s < 8) :
    (ys,b) ∈ outputs rs s ↔ ∃ v ∈ unions (active s), baseTag v = b ∧ fits rs ys v := by
  induction rs generalizing s ys with
  | nil => cases ys <;> simp [outputs, fits, mem_tails]
  | cons i rs ih =>
    have hsub : ∀ j ∈ rs, j ∈ rows := fun j hj => hr j (by simp [hj])
    cases ys with
    | nil => simp [outputs,prepend,fits]
    | cons y ys =>
      cases y with
      | true =>
        simpa [outputs,prepend,fits] using ih ys s hsub hs
      | false =>
        have hi := hr i (by simp)
        have hs' : s &&& allow i < 8 := Nat.lt_of_le_of_lt Nat.and_le_left hs
        have h := ih ys (s &&& allow i) hsub hs'
        simp only [activation i s hi hs, filter_unions] at h
        simp [outputs,prepend,fits]
        rw [h]
        grind

def make (f : Nat → Nat) : List Nat := [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7]

theorem read_make (f : Nat → Nat) (x : Nat) (hx : x < 8) :
    (make f).getD x 0 = f x := by
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def table : List Nat → List Nat
  | [] => make (fun s => (tails s).length)
  | i::rs => let t := table rs; make (fun s => t.getD (s &&& allow i) 0 + t.getD s 0)

theorem length_spec (rs : List Nat) (s : Nat) (hs : s < 8) :
    (outputs rs s).length = (table rs).getD s 0 := by
  induction rs generalizing s with
  | nil => rw [table, read_make _ s hs, outputs, List.length_map]
  | cons i rs ih =>
    have hs' : s &&& allow i < 8 := Nat.lt_of_le_of_lt Nat.and_le_left hs
    simp only [table,read_make _ s hs,outputs,List.length_append,List.length_map]
    rw [ih _ hs', ih _ hs]

theorem counted : (outputs rows 7).length = 1000003 := by
  rw [length_spec rows 7 (by decide)]
  decide +kernel

/-- Concatenating column sets corresponds to taking unions from each. -/
theorem join (xs ys : List Nat) (v : Nat) :
    v ∈ unions (xs ++ ys) ↔ ∃ x ∈ unions xs, ∃ y ∈ unions ys, x ||| y = v := by
  induction xs generalizing v with
  | nil => simp [unions]
  | cons a xs ih =>
    simp only [List.cons_append, unions_cons, ih]
    constructor
    · rintro (⟨x,hx,y,hy,rfl⟩|⟨w,⟨x,hx,y,hy,rfl⟩,rfl⟩)
      · exact ⟨x,Or.inl hx,y,hy,rfl⟩
      · exact ⟨a ||| x,Or.inr ⟨x,hx,rfl⟩,y,hy,Nat.or_assoc a x y⟩
    · rintro ⟨x,hx|⟨z,hz,rfl⟩,y,hy,rfl⟩
      · exact Or.inl ⟨x,hx,y,hy,rfl⟩
      · exact Or.inr ⟨z ||| y,⟨z,hz,y,hy,rfl⟩,(Nat.or_assoc a z y).symm⟩

theorem absent (rs : List Nat) (x i : Nat) (hx : x ∈ unions (singles rs))
    (hi : i ∉ rs) : x.testBit i = false := by
  induction rs generalizing x with
  | nil =>
    simp [singles,unions] at hx
    subst x
    simp
  | cons j rs ih =>
    simp only [singles,List.map_cons,unions_cons] at hx
    simp only [List.mem_cons,not_or] at hi
    rcases hx with hx|⟨y,hy,rfl⟩
    · exact ih x hx hi.2
    · simp [Nat.testBit_or,Ne.symm hi.1,ih y hy hi.2]

theorem common (v x : Nat) (hx : x ∈ unions (singles rows)) :
    baseTag (v ||| x) = baseTag v := by
  have h0 : x % 2^4 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases h : i < 4
    · have h' : i ∉ rows := by simp [rows]; omega
      simp [absent rows x i hx h']
    · simp [h]
  have htag := absent rows x 21 hx (by decide)
  unfold baseTag
  change (v ||| x) % 2^4 + _ = v % 2^4 + _
  rw [Nat.or_mod_two_pow, h0, Nat.or_zero, Nat.testBit_or, htag, Bool.or_false]

/-- Adding any subset of singleton columns can only add bits. -/
theorem fits_added (v x : Nat) (rs : List Nat) :
    fits rs (rs.map (v ||| x).testBit) v := by
  induction rs with
  | nil => simp [fits]
  | cons i rs ih =>
    simp [fits, Nat.testBit_or, ih]
    cases v.testBit i <;> simp

/-- Conversely, any compatible vector can be completed with singleton columns. -/
theorem fill (v : Nat) (rs : List Nat) (ys : List Bool) (h : fits rs ys v) (hn : rs.Nodup) :
    ∃ x ∈ unions (singles rs), rs.map (v ||| x).testBit = ys := by
  induction rs generalizing ys with
  | nil => cases ys <;> simp_all [fits,unions,singles]
  | cons i rs ih =>
    obtain ⟨hni,hns⟩ := List.nodup_cons.mp hn
    cases ys with
    | nil => simp [fits] at h
    | cons y ys =>
      rw [fits] at h
      obtain ⟨x,hx,he⟩ := ih ys h.2 hns
      simp only [singles, List.map_cons, unions_cons]
      cases y with
      | false =>
        have hz : v.testBit i = false := by simpa using h.1
        refine ⟨x,Or.inl hx,?_⟩
        simp [he,Nat.testBit_or,hz,absent rs x i hx hni]
      | true =>
        have hsame : rs.map (v ||| (2^i ||| x)).testBit = rs.map (v ||| x).testBit := by
          apply List.map_congr_left
          intro j hj
          have hne : i ≠ j := by rintro rfl; contradiction
          simp [Nat.testBit_or,hne]
        exact ⟨2^i ||| x, Or.inr ⟨x,hx,rfl⟩, by simp [hsame, he, Nat.testBit_or]⟩

def signature (x : Nat) : Signature := (rows.map x.testBit, baseTag x)

theorem exact_signatures (z : Signature) :
    z ∈ outputs rows 7 ↔ ∃ x ∈ unions columns, signature x = z := by
  rcases z with ⟨ys,b⟩
  rw [output_spec rows ys 7 b (fun _ hi => hi) (by decide)]
  constructor
  · rintro ⟨v,hv,rfl,hf⟩
    obtain ⟨x,hx,he⟩ := fill v rows ys hf (by decide)
    exact ⟨v ||| x, (join _ _ _).mpr ⟨v,hv,x,hx,rfl⟩,by simp [signature,common v x hx,he]⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨v,hv,z,hz,rfl⟩ := (join (active 7) (singles rows) x).mp hx
    simp only [signature, Prod.mk.injEq, common v z hz] at he
    exact ⟨v,hv,he.2,he.1 ▸ fits_added v z rows⟩

theorem shape :
    columns.length = 23 ∧ columns.Nodup ∧
    columns.all (fun c => decide (c < 2^22)) = true ∧
    (columns.map (fun c => (List.range 22).countP c.testBit)).sum = 54 := by
  decide +kernel

theorem small_union (cs : List Nat) (x : Nat)
    (h : ∀ c ∈ cs, c < 2^22) (hx : x ∈ unions cs) : x < 2^22 := by
  induction cs generalizing x with
  | nil =>
    simp [unions] at hx
    subst x
    decide
  | cons c cs ih =>
    have ht : ∀ b ∈ cs, b < 2^22 := fun b hb => h b (by simp [hb])
    rcases (unions_cons c cs x).mp hx with hu | ⟨w,hw,rfl⟩
    · exact ih x ht hu
    · exact Nat.or_lt_two_pow (h c (by simp)) (ih w ht hw)

theorem bound (x : Nat) (hx : x ∈ unions columns) : x < 2^22 :=
  small_union columns x (fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp shape.2.2.1 c hc)) hx

theorem recover {x y : Nat} (hx : x ∈ unions columns) (hy : y ∈ unions columns)
    (he : signature x = signature y) : x = y := by
  simp only [signature,Prod.mk.injEq,baseTag] at he
  obtain ⟨hm,hb⟩ := he
  have hpair : x % 2^4 = y % 2^4 ∧ x.testBit 21 = y.testBit 21 := by
    change x % 16 = y % 16 ∧ _
    split at hb <;> split at hb <;> grind
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h0 : i < 4
  · have h := congrArg (fun a => Nat.testBit a i) hpair.1
    change (x % 2^4).testBit i = (y % 2^4).testBit i at h
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h
    simpa [h0] using h
  by_cases h1 : i < 21
  · have hi : i ∈ rows := by simp [rows]; omega
    exact List.map_inj_left.mp hm i hi
  by_cases h2 : i = 21
  · subst i
    exact hpair.2
  have hz : ¬ i < 22 := by omega
  have zero (v : Nat) (hv : v ∈ unions columns) : v.testBit i = false := by
    have h := Nat.testBit_mod_two_pow v 22 i
    rw [Nat.mod_eq_of_lt (bound v hv)] at h
    simpa [hz] using h
  rw [zero x hx,zero y hy]

noncomputable def raw (z : Signature) : Nat :=
  if hz : z ∈ outputs rows 7 then Classical.choose ((exact_signatures z).mp hz) else 0

theorem raw_spec (z : Signature) (hz : z ∈ outputs rows 7) :
    raw z ∈ unions columns ∧ signature (raw z) = z := by
  rw [raw, dif_pos hz]
  exact Classical.choose_spec ((exact_signatures z).mp hz)

theorem union_count :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length = 1000003 ∧
      ∀ x : Nat, x ∈ xs ↔ x ∈ unions columns := by
  refine ⟨(outputs rows 7).map raw,?_,by rw [List.length_map,counted],?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (unique rows 7)
    intro u v hu hv hne he
    exact hne ((raw_spec u hu).2.symm.trans ((congrArg signature he).trans (raw_spec v hv).2))
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (raw_spec z hz).1
    · intro hx
      have hz : signature x ∈ outputs rows 7 := (exact_signatures _).mpr ⟨x,hx,rfl⟩
      have h := raw_spec (signature x) hz
      exact ⟨signature x,hz,recover h.1 hx h.2⟩

/-- Inclusion of bitsets. Selected rows are precisely the complement of the
    first component in the 22 row labels. The second component is the set of
    selected columns, each identified by its distinct neighborhood mask. -/
def sub (x y : Nat) : Prop := x ||| y = y
abbrev Selection := Nat × (Nat → Prop)

def independent (cs : List Nat) (p : Selection) : Prop :=
  p.1 < 2^22 ∧ ∀ c, p.2 c → c ∈ cs ∧ sub c p.1

def extendsSet (p q : Selection) : Prop :=
  sub q.1 p.1 ∧ ∀ c, p.2 c → q.2 c

def maximal (cs : List Nat) (p : Selection) : Prop :=
  independent cs p ∧ ∀ q, independent cs q → extendsSet p q → p = q

def complete (cs : List Nat) (x : Nat) : Selection := (x, fun c => c ∈ cs ∧ sub c x)

theorem refl_sub (x : Nat) : sub x x := Nat.or_self x

theorem sub_or (x y : Nat) : sub x (x ||| y) := by
  unfold sub
  rw [← Nat.or_assoc,Nat.or_self]

theorem sub_trans {x y z : Nat} (h : sub x y) (g : sub y z) : sub x z := by
  unfold sub at *
  calc x ||| z = x ||| (y ||| z) := by rw [g]
       _ = z := by rw [← Nat.or_assoc,h,g]

theorem or_sub {x y z : Nat} (h : sub x z) (g : sub y z) : sub (x ||| y) z := by
  unfold sub at *
  rw [Nat.or_assoc,g,h]

theorem sub_antisymm {x y : Nat} (h : sub x y) (g : sub y x) : x = y := by
  unfold sub at *
  rw [Nat.or_comm] at g
  exact g.symm.trans h

theorem covered (cs : List Nat) (x y : Nat)
    (hx : x ∈ unions cs) (he : ∀ c ∈ cs, sub c x → sub c y) : sub x y := by
  induction cs generalizing x with
  | nil => simp [unions] at hx; subst x; simp [sub]
  | cons c cs ih =>
    rcases (unions_cons c cs x).mp hx with hu|⟨z,hz,rfl⟩
    · exact ih x hu (fun d hd => he d (by simp [hd]))
    · have hsub : sub z (c ||| z) := by rw [Nat.or_comm]; exact sub_or z c
      exact or_sub (he c (by simp) (sub_or c z))
        (ih z hz (fun d hd h => he d (by simp [hd]) (sub_trans h hsub)))

theorem collect (cs : List Nat) (x : Nat) (p : Nat → Prop) (hp : ∀ c, p c → sub c x) :
    ∃ z ∈ unions cs, sub z x ∧ ∀ c ∈ cs, p c → sub c z := by
  induction cs with
  | nil => exact ⟨0,by simp [unions],by simp [sub],by simp⟩
  | cons c cs ih =>
    obtain ⟨z,hz,hsub,hsel⟩ := ih
    by_cases hc : p c
    · refine ⟨c ||| z,(unions_cons _ _ _).mpr (Or.inr ⟨z,hz,rfl⟩),or_sub (hp c hc) hsub,?_⟩
      intro d hd hd'
      rcases List.mem_cons.mp hd with rfl|h
      · exact sub_or _ _
      · exact sub_trans (hsel d h hd') (by rw [Nat.or_comm]; exact sub_or z c)
    · refine ⟨z,(unions_cons _ _ _).mpr (Or.inl hz),hsub,?_⟩
      intro d hd hd'
      rcases List.mem_cons.mp hd with rfl|h
      · contradiction
      · exact hsel d h hd'

theorem canonical (p : Selection) (h : maximal columns p) :
    p = complete columns p.1 ∧ p.1 ∈ unions columns := by
  have hi := h.1
  constructor
  · exact h.2 (complete columns p.1) ⟨hi.1,fun _ hc => hc⟩ ⟨refl_sub _,hi.2⟩
  · obtain ⟨z,hz,hs,hc⟩ := collect columns p.1 p.2 (fun c h => (hi.2 c h).2)
    have hnew : independent columns (z,p.2) := by
      refine ⟨bound _ hz,?_⟩
      intro c h'
      have hm := (hi.2 c h').1
      exact ⟨hm,hc c hm h'⟩
    have he : p.1 = z := congrArg Prod.fst (h.2 (z,p.2) hnew ⟨hs,fun _ h' => h'⟩)
    rwa [he]

theorem is_maximal (x : Nat) (hx : x ∈ unions columns) :
    maximal columns (complete columns x) := by
  refine ⟨⟨bound _ hx,fun _ h => h⟩,?_⟩
  rintro ⟨y,Q⟩ hq hle
  have he : x = y := sub_antisymm (covered columns x y hx
    (fun c hc hs => (hq.2 c (hle.2 c ⟨hc,hs⟩)).2)) hle.1
  subst y
  apply Prod.ext
  · rfl
  · funext c
    exact propext ⟨hle.2 c,hq.2 c⟩

/-- Exactly one million and three inclusion-maximal independent sets
    for the 23 specified columns on 22 rows, with a duplicate-free list. -/
theorem graph_45 :
    columns.length = 23 ∧ columns.Nodup ∧
    columns.all (fun c => decide (c < 2^22)) = true ∧
    ∃ xs : List Selection, xs.Nodup ∧ xs.length = 1000003 ∧
      ∀ p : Selection, p ∈ xs ↔ maximal columns p := by
  obtain ⟨zs,hz,hl,hs⟩ := union_count
  refine ⟨shape.1,shape.2.1,shape.2.2.1,zs.map (complete columns),?_,by rw [List.length_map,hl],?_⟩
  · exact mapped_unique _ (fun _ _ h => congrArg Prod.fst h) hz
  · intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact is_maximal x ((hs x).mp hx)
    · intro h
      obtain ⟨he,hx⟩ := canonical p h
      exact ⟨p.1,(hs p.1).mpr hx,he.symm⟩

/-! Link the mask representation to ordinary vertex subsets. -/

def archived : List Nat :=
  [5,10,12,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,
   65536,131072,262144,524288,1048576,4169472,2121857,4186234]

theorem same_columns : columns.Perm archived := by
  exact List.Perm.append_left [5,10,12]
    (List.perm_append_comm (l₁ := [4169472,2121857,4186234]) (l₂ := singles rows))

abbrev VertexSets := (Fin 22 → Prop) × (Nat → Prop)

/-- Rows are indexed by Fin 22. Column labels are exactly the distinct
    neighborhood masks in the archived file. An adjacency is a set bit. -/
def noEdge (p : VertexSets) : Prop :=
  ∀ c, p.2 c → c ∈ archived ∧ ∀ i : Fin 22, p.1 i → c.testBit i.val = false

def contains (p q : VertexSets) : Prop :=
  (∀ i, p.1 i → q.1 i) ∧ ∀ c, p.2 c → q.2 c

def maximalSet (p : VertexSets) : Prop :=
  noEdge p ∧ ∀ q, noEdge q → contains p q → p = q

def unpack (p : Selection) : VertexSets := (fun i => p.1.testBit i.val = false,p.2)

theorem outside {x n i : Nat} (hx : x < 2^n) (hi : n ≤ i) : x.testBit i = false := by
  have h := Nat.testBit_mod_two_pow x n i
  rw [Nat.mod_eq_of_lt hx] at h
  simpa [Nat.not_lt.mpr hi] using h

theorem sub_bits {x y : Nat} (hx : x < 2^22) :
    sub x y ↔ ∀ i : Fin 22, y.testBit i.val = false → x.testBit i.val = false := by
  constructor
  · intro h i hi
    have he := congrArg (fun z => Nat.testBit z i.val) h
    change (x ||| y).testBit i.val = y.testBit i.val at he
    simpa [Nat.testBit_or,hi] using he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hy : y.testBit i = true
    · simp [hy]
    have hx' : x.testBit i = false := by
      by_cases hi : i < 22
      · exact h ⟨i,hi⟩ (Bool.eq_false_iff.mpr hy)
      · exact outside hx (by omega)
    simp [hx']

theorem pack (P : Nat → Prop) (n : Nat) :
    ∃ x < 2^n, ∀ i < n, x.testBit i = false ↔ P i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    have hb : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    by_cases h : P n
    · refine ⟨x,Nat.lt_trans hx hb,?_⟩
      intro i hi
      by_cases hi' : i=n
      · subst i
        simp [outside hx (Nat.le_refl _),h]
      · exact he i (by omega)
    · refine ⟨2^n ||| x,Nat.or_lt_two_pow hb (Nat.lt_trans hx hb),?_⟩
      intro i hi
      by_cases hi' : n=i
      · subst i
        simp [Nat.testBit_or,h]
      · simpa [Nat.testBit_or,hi'] using he i (by omega)

theorem represent (p : VertexSets) :
    ∃ x : Selection, x.1 < 2^22 ∧ unpack x = p := by
  let P : Nat → Prop := fun i => if hi : i < 22 then p.1 ⟨i,hi⟩ else False
  obtain ⟨z,hz,he⟩ := pack P 22
  refine ⟨(z,p.2),hz,Prod.ext ?_ rfl⟩
  funext i
  apply propext
  simpa [P,i.isLt] using he i.val i.isLt

theorem same_set {x y : Selection} (hx : x.1 < 2^22) (hy : y.1 < 2^22)
    (he : unpack x = unpack y) : x = y := by
  have ha := congrArg Prod.fst he
  apply Prod.ext
  · apply sub_antisymm
    · exact (sub_bits hx).mpr (fun i => Eq.mpr (congrFun ha i))
    · exact (sub_bits hy).mpr (fun i => Eq.mp (congrFun ha i))
  · change (unpack x).2 = (unpack y).2
    exact congrArg Prod.snd he

theorem independent_iff {x : Selection} (hx : x.1 < 2^22) :
    independent columns x ↔ noEdge (unpack x) := by
  have hb (c : Nat) (hc : c ∈ columns) : c < 2^22 :=
    of_decide_eq_true (List.all_eq_true.mp shape.2.2.1 c hc)
  constructor
  · intro h c hc
    obtain ⟨hm,hs⟩ := h.2 c hc
    exact ⟨same_columns.mem_iff.mp hm,(sub_bits (hb c hm)).mp hs⟩
  · intro h
    refine ⟨hx,?_⟩
    intro c hc
    obtain ⟨hm,hs⟩ := h c hc
    have ht := same_columns.mem_iff.mpr hm
    exact ⟨ht,(sub_bits (hb c ht)).mpr hs⟩

theorem contains_iff {x y : Selection} (hy : y.1 < 2^22) :
    extendsSet x y ↔ contains (unpack x) (unpack y) :=
  and_congr (sub_bits hy) Iff.rfl

theorem maximal_iff {x : Selection} (hx : x.1 < 2^22) :
    maximal columns x ↔ maximalSet (unpack x) := by
  constructor
  · intro h
    refine ⟨(independent_iff hx).mp h.1,?_⟩
    intro q hq hi
    obtain ⟨y,hy,rfl⟩ := represent q
    exact congrArg unpack (h.2 y ((independent_iff hy).mpr hq) ((contains_iff hy).mpr hi))
  · intro h
    refine ⟨(independent_iff hx).mpr h.1,?_⟩
    intro y hy hi
    exact same_set hx hy.1 (h.2 (unpack y) ((independent_iff hy.1).mp hy)
      ((contains_iff hy.1).mp hi))

/-- The concrete graph has exactly 1,000,003 maximal independent vertex
    subsets under ordinary coordinatewise inclusion. -/
theorem upper45 :
    archived.length = 23 ∧ archived.Nodup ∧
    (archived.map (fun c => (List.range 22).countP c.testBit)).sum = 54 ∧
    ∃ xs : List VertexSets, xs.Nodup ∧ xs.length = 1000003 ∧
      ∀ p : VertexSets, p ∈ xs ↔ maximalSet p := by
  obtain ⟨_,_,_,zs,hz,hl,hs⟩ := graph_45
  refine ⟨by decide,by decide,by decide +kernel,zs.map unpack,?_,by rw [List.length_map,hl],?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hz
    intro x y h1 h2 hne he
    exact hne (same_set ((hs x).mp h1).1.1 ((hs y).mp h2).1.1 he)
  · intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz',rfl⟩
      have hm := (hs z).mp hz'
      exact (maximal_iff hm.1.1).mp hm
    · intro h
      obtain ⟨z,hz',rfl⟩ := represent p
      exact ⟨z,(hs z).mpr ((maximal_iff hz').mpr h),rfl⟩

#print axioms upper45
#print axioms shape
#print axioms counted
#print axioms output_spec
#print axioms exact_signatures
#print axioms union_count
#print axioms graph_45
end Atlas45
