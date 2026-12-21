import Init
set_option maxRecDepth 1500
set_option maxHeartbeats 600000
namespace AtlasFinite

/-- Enumerate Boolean words once each in lexicographic order. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

def tally (n : Nat) (select : List Bool → Bool) : Nat :=
  (words n).countP select

theorem tally_succ (n : Nat) (p : List Bool → Bool) :
    tally (n+1) p = tally n (fun w => p (false::w)) + tally n (fun w => p (true::w)) := by
  simp only [tally, words, List.countP_append, List.countP_map]
  rfl

theorem tally_zero (n : Nat) : tally n (fun _ => false) = 0 := by
  simp [tally]

theorem mem_words (n : Nat) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem prepend_nodup (b : Bool) (ws : List (List Bool)) (h : ws.Nodup) :
    (ws.map (b :: ·)).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.nodup_cons] at h
    simp [h.1, ih h.2]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨prepend_nodup false _ ih, prepend_nodup true _ ih, ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    simp

theorem filter_nodup (p : List Bool → Bool) (ws : List (List Bool)) (h : ws.Nodup) :
    (ws.filter p).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.nodup_cons] at h
    cases hw : p w <;> simp [hw, ih h.2, h.1]

/-- Exactly k distinct Boolean words of length n pass p. -/
def Exactly (n : Nat) (p : List Bool → Bool) (k : Nat) : Prop :=
  ∃ ws : List (List Bool), ws.Nodup ∧ (∀ w, w ∈ ws ↔ w.length = n ∧ p w = true) ∧ ws.length = k

theorem exact_of_tally {n k : Nat} {p : List Bool → Bool} (h : tally n p = k) :
    Exactly n p k := by
  refine ⟨(words n).filter p, filter_nodup p _ (words_nodup n), ?_, ?_⟩
  · intro w
    rw [List.mem_filter, mem_words]
  · rw [← List.countP_eq_length_filter]
    exact h

/- A principal down-set is a bit mask in ascending vertex order. Its
   highest bit is its own vertex. The subset tests check transitivity. -/
def posetCheck (down : List Nat) : Bool :=
  (List.range down.length).all fun i =>
    let a := down.getD i 0
    (a >>> i == 1) && (List.range (i+1)).all fun j =>
      !(a.testBit j) || ((a &&& down.getD j 0) == down.getD j 0)

/-- Order rows by decreasing vertex label. Bit zero of each returned
    mask refers to the next smaller vertex, bit one to its predecessor. -/
def lowerRows (down : List Nat) : List Nat :=
  (List.range down.length).reverse.map fun i =>
    (List.range i).foldl (fun s j =>
      if (down.getD i 0).testBit j then s ||| (1 <<< (i-1-j)) else s) 0

def includes : List Bool → Nat → Bool
  | [], _ => true
  | b::w, r => (!(r.testBit 0) || b) && includes w (r >>> 1)

def ideal : List Nat → List Bool → Bool
  | [], _ => true
  | _::_, [] => false
  | d::ds, b::w => (!b || includes w d) && ideal ds w

theorem includes_zero (w : List Bool) : includes w 0 = true := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [includes, ih]

theorem includes_or (w : List Bool) (a b : Nat) :
    includes w (a ||| b) = (includes w a && includes w b) := by
  induction w generalizing a b with
  | nil => rfl
  | cons c w ih =>
    simp only [includes, Nat.testBit_or, Nat.shiftRight_or_distrib, ih]
    cases c <;> cases a.testBit 0 <;> cases b.testBit 0 <;> simp

def idealCount (rows : List Nat) (r : Nat) : Nat :=
  tally rows.length (fun w => includes w r && ideal rows w)

theorem ideal_base (r : Nat) : idealCount [] r = 1 := by rfl

theorem ideal_free (d : Nat) (ds : List Nat) (r x y : Nat)
    (h : r.testBit 0 = false)
    (l : idealCount ds (r >>> 1) = x)
    (q : idealCount ds ((r >>> 1) ||| d) = y) :
    idealCount (d::ds) r = x+y := by
  rw [← l, ← q]
  simp only [idealCount, List.length_cons, tally_succ, includes, ideal, h, includes_or]
  simp [Bool.and_assoc]

theorem ideal_forced (d : Nat) (ds : List Nat) (r x : Nat)
    (h : r.testBit 0 = true)
    (q : idealCount ds ((r >>> 1) ||| d) = x) :
    idealCount (d::ds) r = x := by
  rw [← q]
  simp only [idealCount, List.length_cons, tally_succ, includes, ideal, h, includes_or]
  simp [Bool.and_assoc, tally_zero]

theorem count_ideals (down : List Nat) (n : Nat)
    (h : idealCount (lowerRows down) 0 = n) :
    tally down.length (ideal (lowerRows down)) = n := by
  simpa [idealCount, lowerRows, includes_zero] using h

/-- A row is the constant offset paired with the remaining integer coefficients. -/
abbrev Row := Int × List Int

def dot : List Int → List Bool → Int
  | [], _ => 0
  | _, [] => 0
  | x::xs, b::bs => (if b then x else 0) + dot xs bs

def isBit (z : Int) : Bool := z == 0 || z == 1

def good (r : Row) (w : List Bool) : Bool := isBit (r.1 + dot r.2 w)

def passes (rs : Option (List Row)) (w : List Bool) : Bool :=
  match rs with
  | none => false
  | some xs => xs.all (fun r => good r w)

def consume (b : Bool) (r : Row) : Row :=
  (r.1 + (if b then r.2.headD 0 else 0), r.2.tail)

/-- A constant row is already decided independently of every remaining bit. -/
def prune (r : Row) (rest : Option (List Row)) : Option (List Row) :=
  if r.2.all (· == 0) then
    if isBit r.1 then rest else none
  else rest.map (r :: ·)

def step (b : Bool) : List Row → Option (List Row)
  | [] => some []
  | r :: rs => prune (consume b r) (step b rs)

theorem dot_zero (xs : List Int) (w : List Bool) (h : xs.all (· == 0) = true) :
    dot xs w = 0 := by
  induction xs generalizing w with
  | nil => cases w <;> rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases w with
    | nil => rfl
    | cons b bs => simp [dot, h.1, ih bs (by simpa using h.2)]

theorem consume_ok (r : Row) (b : Bool) (w : List Bool) :
    good r (b::w) = good (consume b r) w := by
  rcases r with ⟨s, xs⟩
  cases xs <;> simp [good, dot, consume, Int.add_assoc]

theorem prune_ok (r : Row) (rest : Option (List Row)) (w : List Bool) :
    passes (prune r rest) w = (good r w && passes rest w) := by
  unfold prune
  split
  · next h =>
    simp only [good, dot_zero _ w h, Int.add_zero]
    cases he : isBit r.1 <;> simp [passes]
  · cases rest <;> simp [passes]

theorem step_ok (b : Bool) (rs : List Row) (w : List Bool) :
    passes (step b rs) w = passes (some rs) (b::w) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [step, prune_ok, ih, ← consume_ok]
    simp [passes]

def countRows (n : Nat) (rs : Option (List Row)) : Nat := tally n (passes rs)

theorem impossible (n : Nat) : countRows n none = 0 := by
  exact tally_zero n

theorem branch (n : Nat) (rs : List Row) (x y : Nat)
    (h0 : countRows n (step false rs) = x)
    (h1 : countRows n (step true rs) = y) :
    countRows (n+1) (some rs) = x+y := by
  rw [← h0, ← h1, countRows, tally_succ]
  unfold countRows
  rw [show (fun w => passes (some rs) (false :: w)) = passes (step false rs) from
        funext (fun w => (step_ok false rs w).symm),
      show (fun w => passes (some rs) (true :: w)) = passes (step true rs) from
        funext (fun w => (step_ok true rs w).symm)]

theorem count_graph (k : Nat) (rows : List (List Int)) (m : Nat)
    (h : countRows k (some (rows.map (fun r => (0,r)))) = m) :
    tally k (fun w => rows.all (fun r => isBit (dot r w))) = m := by
  unfold countRows at h
  rw [show passes (some (rows.map (fun r => (0,r)))) = (fun w => rows.all (fun r => isBit (dot r w))) by
          funext w
          simp [passes, List.all_map, good, Function.comp_def]] at h
  exact h

end AtlasFinite

namespace AtlasFinite

def down : List Nat := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3591, 5688, 8384, 17664, 32768, 131071]
def row17 : List Nat := []
def row16 : List Nat := 0 :: row17
def row15 : List Nat := 0 :: row16
def row14 : List Nat := 0 :: row15
def row13 : List Nat := 0 :: row14
def row12 : List Nat := 0 :: row13
def row11 : List Nat := 0 :: row12
def row10 : List Nat := 0 :: row11
def row9 : List Nat := 0 :: row10
def row8 : List Nat := 0 :: row9
def row7 : List Nat := 0 :: row8
def row6 : List Nat := 0 :: row7
def row5 : List Nat := 1795 :: row6
def row4 : List Nat := 454 :: row5
def row3 : List Nat := 96 :: row4
def row2 : List Nat := 40 :: row3
def row1 : List Nat := 0 :: row2
def row0 : List Nat := 65535 :: row1
theorem p19 : idealCount row16 1 = 1 := ideal_forced 0 row17 1 1 rfl (ideal_base 0)
theorem p20 : idealCount row15 3 = 1 := ideal_forced 0 row16 3 1 rfl p19
theorem p21 : idealCount row14 7 = 1 := ideal_forced 0 row15 7 1 rfl p20
theorem p22 : idealCount row13 15 = 1 := ideal_forced 0 row14 15 1 rfl p21
theorem p23 : idealCount row12 31 = 1 := ideal_forced 0 row13 31 1 rfl p22
theorem p24 : idealCount row11 63 = 1 := ideal_forced 0 row12 63 1 rfl p23
theorem p25 : idealCount row10 127 = 1 := ideal_forced 0 row11 127 1 rfl p24
theorem p26 : idealCount row9 255 = 1 := ideal_forced 0 row10 255 1 rfl p25
theorem p27 : idealCount row8 511 = 1 := ideal_forced 0 row9 511 1 rfl p26
theorem p28 : idealCount row7 1023 = 1 := ideal_forced 0 row8 1023 1 rfl p27
theorem p29 : idealCount row6 2047 = 1 := ideal_forced 0 row7 2047 1 rfl p28
theorem p30 : idealCount row5 4095 = 1 := ideal_forced 1795 row6 4095 1 rfl p29
theorem p31 : idealCount row4 8191 = 1 := ideal_forced 454 row5 8191 1 rfl p30
theorem p32 : idealCount row3 16383 = 1 := ideal_forced 96 row4 16383 1 rfl p31
theorem p33 : idealCount row2 32767 = 1 := ideal_forced 40 row3 32767 1 rfl p32
theorem p34 : idealCount row1 65535 = 1 := ideal_forced 0 row2 65535 1 rfl p33
theorem p35 : idealCount row16 0 = 2 := ideal_free 0 row17 0 1 1 rfl (ideal_base 0) (ideal_base 0)
theorem p36 : idealCount row15 0 = 4 := ideal_free 0 row16 0 2 2 rfl p35 p35
theorem p37 : idealCount row14 0 = 8 := ideal_free 0 row15 0 4 4 rfl p36 p36
theorem p38 : idealCount row13 1 = 8 := ideal_forced 0 row14 1 8 rfl p37
theorem p39 : idealCount row12 3 = 8 := ideal_forced 0 row13 3 8 rfl p38
theorem p40 : idealCount row11 7 = 8 := ideal_forced 0 row12 7 8 rfl p39
theorem p41 : idealCount row10 15 = 8 := ideal_forced 0 row11 15 8 rfl p40
theorem p42 : idealCount row9 31 = 8 := ideal_forced 0 row10 31 8 rfl p41
theorem p43 : idealCount row8 63 = 8 := ideal_forced 0 row9 63 8 rfl p42
theorem p44 : idealCount row7 127 = 8 := ideal_forced 0 row8 127 8 rfl p43
theorem p45 : idealCount row6 255 = 8 := ideal_forced 0 row7 255 8 rfl p44
theorem p46 : idealCount row5 510 = 9 := ideal_free 1795 row6 510 8 1 rfl p45 p29
theorem p47 : idealCount row13 14 = 2 := ideal_free 0 row14 14 1 1 rfl p21 p21
theorem p48 : idealCount row12 28 = 4 := ideal_free 0 row13 28 2 2 rfl p47 p47
theorem p49 : idealCount row11 56 = 8 := ideal_free 0 row12 56 4 4 rfl p48 p48
theorem p50 : idealCount row10 113 = 8 := ideal_forced 0 row11 113 8 rfl p49
theorem p51 : idealCount row9 227 = 8 := ideal_forced 0 row10 227 8 rfl p50
theorem p52 : idealCount row8 455 = 8 := ideal_forced 0 row9 455 8 rfl p51
theorem p53 : idealCount row7 911 = 8 := ideal_forced 0 row8 911 8 rfl p52
theorem p54 : idealCount row6 1823 = 8 := ideal_forced 0 row7 1823 8 rfl p53
theorem p55 : idealCount row13 0 = 16 := ideal_free 0 row14 0 8 8 rfl p37 p37
theorem p56 : idealCount row12 0 = 32 := ideal_free 0 row13 0 16 16 rfl p55 p55
theorem p57 : idealCount row11 0 = 64 := ideal_free 0 row12 0 32 32 rfl p56 p56
theorem p58 : idealCount row10 1 = 64 := ideal_forced 0 row11 1 64 rfl p57
theorem p59 : idealCount row9 3 = 64 := ideal_forced 0 row10 3 64 rfl p58
theorem p60 : idealCount row8 7 = 64 := ideal_forced 0 row9 7 64 rfl p59
theorem p61 : idealCount row7 14 = 128 := ideal_free 0 row8 14 64 64 rfl p60 p60
theorem p62 : idealCount row6 29 = 128 := ideal_forced 0 row7 29 128 rfl p61
theorem p63 : idealCount row5 58 = 136 := ideal_free 1795 row6 58 128 8 rfl p62 p54
theorem p64 : idealCount row4 116 = 145 := ideal_free 454 row5 116 136 9 rfl p63 p46
theorem p65 : idealCount row10 126 = 2 := ideal_free 0 row11 126 1 1 rfl p24 p24
theorem p66 : idealCount row9 252 = 4 := ideal_free 0 row10 252 2 2 rfl p65 p65
theorem p67 : idealCount row8 505 = 4 := ideal_forced 0 row9 505 4 rfl p66
theorem p68 : idealCount row7 1011 = 4 := ideal_forced 0 row8 1011 4 rfl p67
theorem p69 : idealCount row6 2023 = 4 := ideal_forced 0 row7 2023 4 rfl p68
theorem p70 : idealCount row10 14 = 16 := ideal_free 0 row11 14 8 8 rfl p40 p40
theorem p71 : idealCount row9 28 = 32 := ideal_free 0 row10 28 16 16 rfl p70 p70
theorem p72 : idealCount row8 57 = 32 := ideal_forced 0 row9 57 32 rfl p71
theorem p73 : idealCount row7 115 = 32 := ideal_forced 0 row8 115 32 rfl p72
theorem p74 : idealCount row6 231 = 32 := ideal_forced 0 row7 231 32 rfl p73
theorem p75 : idealCount row5 462 = 36 := ideal_free 1795 row6 462 32 4 rfl p74 p69
theorem p76 : idealCount row10 112 = 16 := ideal_free 0 row11 112 8 8 rfl p49 p49
theorem p77 : idealCount row9 224 = 32 := ideal_free 0 row10 224 16 16 rfl p76 p76
theorem p78 : idealCount row8 449 = 32 := ideal_forced 0 row9 449 32 rfl p77
theorem p79 : idealCount row7 899 = 32 := ideal_forced 0 row8 899 32 rfl p78
theorem p80 : idealCount row6 1799 = 32 := ideal_forced 0 row7 1799 32 rfl p79
theorem p81 : idealCount row10 0 = 128 := ideal_free 0 row11 0 64 64 rfl p57 p57
theorem p82 : idealCount row9 0 = 256 := ideal_free 0 row10 0 128 128 rfl p81 p81
theorem p83 : idealCount row8 1 = 256 := ideal_forced 0 row9 1 256 rfl p82
theorem p84 : idealCount row7 2 = 512 := ideal_free 0 row8 2 256 256 rfl p83 p83
theorem p85 : idealCount row6 5 = 512 := ideal_forced 0 row7 5 512 rfl p84
theorem p86 : idealCount row5 10 = 544 := ideal_free 1795 row6 10 512 32 rfl p85 p80
theorem p87 : idealCount row4 20 = 580 := ideal_free 454 row5 20 544 36 rfl p86 p75
theorem p88 : idealCount row3 40 = 725 := ideal_free 96 row4 40 580 145 rfl p87 p64
theorem p89 : idealCount row8 510 = 2 := ideal_free 0 row9 510 1 1 rfl p26 p26
theorem p90 : idealCount row7 1021 = 2 := ideal_forced 0 row8 1021 2 rfl p89
theorem p91 : idealCount row6 2043 = 2 := ideal_forced 0 row7 2043 2 rfl p90
theorem p92 : idealCount row8 62 = 16 := ideal_free 0 row9 62 8 8 rfl p42 p42
theorem p93 : idealCount row7 125 = 16 := ideal_forced 0 row8 125 16 rfl p92
theorem p94 : idealCount row6 251 = 16 := ideal_forced 0 row7 251 16 rfl p93
theorem p95 : idealCount row5 502 = 18 := ideal_free 1795 row6 502 16 2 rfl p94 p91
theorem p96 : idealCount row8 454 = 16 := ideal_free 0 row9 454 8 8 rfl p51 p51
theorem p97 : idealCount row7 909 = 16 := ideal_forced 0 row8 909 16 rfl p96
theorem p98 : idealCount row6 1819 = 16 := ideal_forced 0 row7 1819 16 rfl p97
theorem p99 : idealCount row8 6 = 128 := ideal_free 0 row9 6 64 64 rfl p59 p59
theorem p100 : idealCount row7 12 = 256 := ideal_free 0 row8 12 128 128 rfl p99 p99
theorem p101 : idealCount row6 24 = 512 := ideal_free 0 row7 24 256 256 rfl p100 p100
theorem p102 : idealCount row5 48 = 528 := ideal_free 1795 row6 48 512 16 rfl p101 p98
theorem p103 : idealCount row4 96 = 546 := ideal_free 454 row5 96 528 18 rfl p102 p95
theorem p104 : idealCount row8 504 = 8 := ideal_free 0 row9 504 4 4 rfl p66 p66
theorem p105 : idealCount row7 1009 = 8 := ideal_forced 0 row8 1009 8 rfl p104
theorem p106 : idealCount row6 2019 = 8 := ideal_forced 0 row7 2019 8 rfl p105
theorem p107 : idealCount row8 56 = 64 := ideal_free 0 row9 56 32 32 rfl p71 p71
theorem p108 : idealCount row7 113 = 64 := ideal_forced 0 row8 113 64 rfl p107
theorem p109 : idealCount row6 227 = 64 := ideal_forced 0 row7 227 64 rfl p108
theorem p110 : idealCount row5 454 = 72 := ideal_free 1795 row6 454 64 8 rfl p109 p106
theorem p111 : idealCount row8 448 = 64 := ideal_free 0 row9 448 32 32 rfl p77 p77
theorem p112 : idealCount row7 897 = 64 := ideal_forced 0 row8 897 64 rfl p111
theorem p113 : idealCount row6 1795 = 64 := ideal_forced 0 row7 1795 64 rfl p112
theorem p114 : idealCount row8 0 = 512 := ideal_free 0 row9 0 256 256 rfl p82 p82
theorem p115 : idealCount row7 0 = 1024 := ideal_free 0 row8 0 512 512 rfl p114 p114
theorem p116 : idealCount row6 0 = 2048 := ideal_free 0 row7 0 1024 1024 rfl p115 p115
theorem p117 : idealCount row5 0 = 2112 := ideal_free 1795 row6 0 2048 64 rfl p116 p113
theorem p118 : idealCount row4 0 = 2184 := ideal_free 454 row5 0 2112 72 rfl p117 p110
theorem p119 : idealCount row3 0 = 2730 := ideal_free 96 row4 0 2184 546 rfl p118 p103
theorem p120 : idealCount row2 0 = 3455 := ideal_free 40 row3 0 2730 725 rfl p119 p88
theorem p121 : idealCount row1 0 = 6910 := ideal_free 0 row2 0 3455 3455 rfl p120 p120
theorem p122 : idealCount row0 0 = 6911 := ideal_free 65535 row1 0 6910 1 rfl p121 p34
theorem witness : posetCheck down = true ∧ down.length = 17 ∧
    Exactly down.length (ideal (lowerRows down)) 6911 :=
  ⟨by decide +kernel, rfl, exact_of_tally (count_ideals down 6911 p122)⟩

#print axioms witness
end AtlasFinite
