import Lean.Environment
import Lean.Util.FoldConsts

/-!
# Compare the theorem types with a separate specification

The two candidate files are read as data, never imported. This comparison
does not recheck the proof bodies, which are covered by ReplayBundle.
It asks the Lean kernel to typecheck an identity function between the
closed propositions, in each direction, in an environment with no imports
from the project being tested.
-/

set_option autoImplicit false
open Lean

def accepts (env : Environment) (src dst : Expr) : Bool :=
  let idTerm := mkLambda (Name.mkSimple "x") .default src (mkBVar 0)
  let idType := mkForall (Name.mkSimple "x") .default src dst
  let decl : Declaration := .thmDecl {
    name := "IndependentCheck.pass".toName
    levelParams := []
    type := idType
    value := idTerm
  }
  match env.addDeclCore 0 decl (cancelTk? := none) (doCheck := true) with
  | .ok _ => true
  | .error _ => false

def testGoal (env : Environment) (data : ModuleData) (claim goal : Name) (expected : Bool) :
    IO Unit := do
  if env.contains claim then throw <| IO.userError s!"Contamination at {claim}"
  let some (.thmInfo info) := data.constants.find? (·.name == claim)
    | throw <| IO.userError s!"Missing candidate {claim}"
  if !info.levelParams.isEmpty then throw <| IO.userError "Unexpected universe parameters"
  for c in info.type.getUsedConstants do
    unless env.contains c do throw <| IO.userError s!"Unrecognized symbol {c} in {claim}"
  let some (.defnInfo val) := env.find? goal | throw <| IO.userError s!"Missing goal {goal}"
  if val.type != mkSort levelZero then throw <| IO.userError s!"Expected a proposition {goal}"
  let target := mkConst goal
  let forward := accepts env info.type target
  let backward := accepts env target info.type
  unless forward == expected && backward == expected do
    throw <| IO.userError s!"Unexpected comparison {claim} / {goal} ({forward}, {backward})"
  if expected then IO.println s!"Matched {claim} with {goal}"
  else IO.println s!"Rejected control {claim} versus {goal}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [a,b] := args | throw <| IO.userError "Expected the Part I and linear bound files"
  let env ← importModules #[{module := "Question1183".toName}] {}
  let (part,_) ← readModuleData (System.FilePath.mk a)
  let (linear,_) ← readModuleData (System.FilePath.mk b)
  let matchPart := testGoal env part "Erdos1183.part_I".toName
  matchPart "Question1183.order".toName true
  testGoal env part "Erdos1183.exact_size".toName "Question1183.prescribedSize".toName true
  testGoal env linear "Erdos1183.sublattices".toName "Question1183.elementary".toName true
  matchPart "Question1183.quadraticControl".toName false
  matchPart "Question1183.unionControl".toName false
  matchPart "Question1183.prescribedSize".toName false
  IO.println "PASS. Three independent specifications matched and all three controls were rejected."
