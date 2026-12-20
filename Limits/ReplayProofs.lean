import Lean
import Lean.Replay
set_option autoImplicit false
open Lean

/-- Replay one project's module in a new environment over its imports.
    A separate process for each module keeps memory use bounded. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [src] := args | throw <| IO.userError "Give the name of one module"
  let (d,_) ← readModuleData (System.FilePath.mk (src ++ ".olean"))
  let base ← importModules d.imports {}
  let mut extra : Std.HashMap Name ConstantInfo := {}
  let mut skip := 0
  let mut names : Array Name := #[]
  for ci in d.constants do
    unless base.constants.contains ci.name do
      if ci.isUnsafe || ci.isPartial then
        skip := skip + 1
        names := names.push ci.name
      else
        if ci.isAxiom then
          throw <| IO.userError s!"Extra axiom {ci.name}"
        extra := extra.insert ci.name ci
  if extra.isEmpty then
    throw <| IO.userError s!"Nothing to check in {src}"
  let checked ← base.replay extra
  for (n,_) in extra do
    unless checked.contains n do
      throw <| IO.userError s!"Missing {n}"
  IO.println s!"PASS {src}  replayed {extra.size}, skipped {skip} unsafe or partial declarations {names}"
