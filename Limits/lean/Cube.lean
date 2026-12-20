import Std
set_option autoImplicit false
namespace Cube
inductive W : Nat → Type where
 | nil : W 0
 | cons {n : Nat} (a : Bool) (x : W n) : W (n+1)
deriving DecidableEq, Repr

def wt : {n : Nat} → W n → Nat
 | _, .nil => 0
 | _, .cons a x => a.toNat + wt x

def dist : {n : Nat} → W n → W n → Nat
 | _, .nil, .nil => 0
 | _, .cons a x, .cons b y => (if a = b then 0 else 1) + dist x y

def sum : (n : Nat) → (W n → Int) → Int
 | 0, f => f .nil
 | n+1, f => sum n (fun w => f (.cons false w)) + sum n (fun w => f (.cons true w))

def maj : {n : Nat} → W n → W n → W n → W n
 | _, .nil, .nil, .nil => .nil
 | _, .cons a x, .cons b y, .cons c z =>
     .cons ((a && b) || (b && c) || (a && c)) (maj x y z)

def ind (p : Prop) [Decidable p] : Int := if p then 1 else 0
def inner (d : Nat) : Int := ind (d=1 ∨ d=3)
def band (d : Nat) : Int := ind (d=5)
def ball (d : Nat) : Int := ind (d≤4)
def big (d : Nat) : Int := ind (d=9)
def near (d : Nat) : Int := ind (d=1)
abbrev Code := W 4 → W 15
def EvenCode (C : Code) : Prop := ∀ i, wt (C i) % 2 = 0
def Distinct (C : Code) : Prop := ∀ i j, C i = C j → i = j
def Covers (C : Code) : Prop := ∀ x : W 15, wt x % 2 = 0 → ∃ i, dist x (C i) ≤ 4
def I (C : Code) (x : W 15) := sum 4 (fun i => inner (dist x (C i)))
def T (C : Code) (x : W 15) := sum 4 (fun i => band (dist x (C i)))
end Cube
