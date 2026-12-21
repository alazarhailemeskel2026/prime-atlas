import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Replay a single clean build in dependency order over Lean and mathlib.
Each extra declaration, including each repeated generated theorem,
is passed through the Lean kernel. Reject new axioms, partial or unsafe
definitions, missing local dependencies, and unexpected transitive axioms.
-/
set_option autoImplicit false
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let current := args
  if current.isEmpty then throw <| IO.userError "Give modules in dependency order."
  let mut modules : Array (Name × ModuleData × CompactedRegion) := #[]
  let mut seen : NameSet := {}
  let mut libs : Array Import := #[]
  for src in current do
    let name := src.toName
    if seen.contains name then throw <| IO.userError s!"Duplicate module {name}."
    let (d,r) ← readModuleData ⟨src.replace "." "/" ++ ".olean"⟩
    if d.isModule then throw <| IO.userError "The batch replay expects ordinary modules."
    for i in d.imports do
      if seen.contains i.module then continue
      unless i.module.getRoot == `Mathlib || i.module.getRoot == `Init ||
          i.module.getRoot == `Lean || i.module.getRoot == `Std do
        throw <| IO.userError s!"Missing earlier local dependency {i.module} of {name}."
      unless libs.contains i do libs := libs.push i
    modules := modules.push (name,d,r)
    seen := seen.insert name
  let mut env ← importModules libs {}
  let mut names : Array Name := #[]
  for (name,d,_) in modules do
    let mut extra : Std.HashMap Name ConstantInfo := {}
    let mut shared : Array Name := #[]
    for ci in d.constants do
      if ci.isAxiom then throw <| IO.userError s!"New axiom {ci.name}."
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsafe or partial declaration {ci.name}."
      else
        let mut entry := ci
        if let some old := env.find? ci.name then
          let .thmInfo proof := ci | throw <| IO.userError s!"Duplicate {ci.name} in {name}."
          let .thmInfo _ := old | throw <| IO.userError s!"Duplicate {ci.name} in {name}."
          unless old.type == ci.type && old.levelParams == ci.levelParams do
            throw <| IO.userError s!"Duplicate declaration {ci.name} in {name}."
          -- Two independent modules may generate the same auxiliary theorem.
          -- Check both proof terms, including their transitive axioms.
          let fresh := Name.num (Name.str .anonymous "_proofReplay") names.size
          if env.contains fresh then throw <| IO.userError s!"Replay name collision {fresh}."
          entry := .thmInfo {proof with name := fresh, all := [fresh]}
          shared := shared.push ci.name
        if extra.contains entry.name then throw <| IO.userError s!"Duplicate {entry.name}."
        extra := extra.insert entry.name entry
        names := names.push entry.name
    env ← env.replay extra
    for (n,_) in extra do
      unless env.contains n do throw <| IO.userError s!"Missing {n}."
    IO.println s!"Replayed {name}  {extra.size} declarations, shared {shared}, none skipped"
    (← IO.getStdout).flush
  if names.isEmpty then throw <| IO.userError "No declarations to replay."
  let collect : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_,report) := (collect.run env).run {}
  IO.println s!"Transitive axioms {report.axioms}"
  for a in report.axioms do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected axiom {a}."
  IO.println s!"PASS {modules.size} modules, {names.size} replayed declarations."
