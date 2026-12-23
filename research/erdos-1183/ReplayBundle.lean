import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Recheck a project against the pinned external libraries

Read the compiled declarations as data. Only Init and Mathlib imports
enter the initial environment. Each project module is added by replay,
in dependency order. The generated executable recursion helpers are
excluded. None of those helpers can justify a theorem.
Two branches may independently generate the same equation theorem.
Coalesce such copies only after comparing the universes, statement
and proof term with a local declaration already replayed.
-/
set_option autoImplicit false
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [src] := args | throw <| IO.userError "Expected one proof manifest"
  let lines := (← IO.FS.readFile src).splitOn "\n" |>.map String.trim
  let modules := lines.filter fun s => !s.isEmpty && !(s.startsWith "+")
  let targets := (lines.filter (·.startsWith "+")).map fun s => (s.drop 1).toName
  if modules.isEmpty || targets.isEmpty then
    throw <| IO.userError "No modules or target theorems"
  let mut all : Array (String × ModuleData) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut deps : Array Import := #[]
  for title in modules do
    if seen.contains title.toName then throw <| IO.userError s!"Duplicate module {title}"
    let (data, _) ← readModuleData (System.FilePath.mk (title ++ ".olean"))
    for i in data.imports do
      if i.module == `Init || i.module.getRoot == `Mathlib then
        unless deps.any (fun j => j.module == i.module) do deps := deps.push i
      else
        unless seen.contains i.module do
          throw <| IO.userError s!"Unexpected import {i.module} in {title}"
    seen := seen.insert title.toName
    all := all.push (title, data)
  let mut env ← importModules deps {}
  let mut skipped : Array Name := #[]
  let mut names : Array Name := #[]
  let mut repeated : Array Name := #[]
  let mut theorems := 0
  for (title, data) in all do
    let mut todo : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if env.contains c.name then
        if let .thmInfo thm := c then
          if let some (.thmInfo old) := env.find? c.name then
            if names.contains c.name && old.levelParams == thm.levelParams &&
                old.type == thm.type && old.value == thm.value then
              repeated := repeated.push c.name
              continue
        throw <| IO.userError s!"Conflicting declaration {c.name}"
      if todo.contains c.name then
        throw <| IO.userError s!"Duplicate in {title}: {c.name}"
      if (c.isUnsafe || c.isPartial) && c.name.toString.endsWith "._unsafe_rec" then
        skipped := skipped.push c.name
      else
        if c.isAxiom || c.isPartial || c.isUnsafe then
          throw <| IO.userError s!"Unexpected declaration {c.name}"
        todo := todo.insert c.name c
        names := names.push c.name
        if let .thmInfo _ := c then theorems := theorems + 1
    if todo.isEmpty then throw <| IO.userError s!"Empty module {title}"
    env ← env.replay todo
    for (n, _) in todo do
      unless env.contains n do throw <| IO.userError s!"Missing {n}"
    IO.println s!"Checked {title}   {todo.size} declarations"
    (← IO.getStdout).flush
  for target in targets do
    unless names.contains target do throw <| IO.userError s!"No local target {target}"
    let some (.thmInfo _) := env.find? target | throw <| IO.userError s!"Not a theorem {target}"
    IO.println s!"Theorem {target}"
  let inspect : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, report) := (inspect.run env).run {}
  IO.println s!"Transitive axioms {report.axioms}"
  for name in report.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
      throw <| IO.userError s!"Unexpected axiom {name}"
  IO.println s!"Repeated equation proofs {repeated.size} {repeated}"
  IO.println s!"Excluded {skipped.size} compiler recursion helpers {skipped}"
  IO.println s!"PASS. {names.size} declarations including {theorems} theorems across {modules.length} modules."
