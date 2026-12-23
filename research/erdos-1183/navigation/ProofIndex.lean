import Lean.DeclarationRange
import Lean.Util.FoldConsts
import Lean.Environment

/-!
# Reference index for the offline reader

Generate a navigation aid from compiled proof terms. Uses the same
module manifest as the verifier. No part of the proof depends on
this utility or the generated index.
-/

set_option autoImplicit false
open Lean

def kindName (c : ConstantInfo) : String :=
  match c with
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | _ => "other"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [manifest,destination] := args | throw <| IO.userError "Expected manifest and output file"
  let lines := (← IO.FS.readFile manifest).splitOn "\n" |>.map String.trim
  let modules := lines.filter fun s => !s.isEmpty && !(s.startsWith "+")
  let imports : Array Import := modules.toArray.map fun s => {module := s.toName}
  let env ← importModules imports {}
  let mut recs : Array (String × ConstantInfo) := #[]
  let mut ids : Std.HashMap Name Nat := {}
  let mut helpers : Std.HashSet Name := {}
  for title in modules do
    let some i := env.getModuleIdx? title.toName
      | throw <| IO.userError s!"Missing module {title}"
    for c in env.header.moduleData[i]!.constants do
      if ids.contains c.name then continue
      if c.isUnsafe || c.isPartial then
        helpers := helpers.insert c.name
        continue
      ids := ids.insert c.name recs.size
      recs := recs.push (title, c)
  IO.FS.withFile destination .write fun out => do
    let mut ranged := 0
    for (m,c) in recs do
      let range := declRangeExt.find? (level := .exported) env c.name <|>
        declRangeExt.find? (level := .server) env c.name
      let start := range.map (·.selectionRange.pos.line) |>.getD 0
      let finish := range.map (·.range.endPos.line) |>.getD 0
      if start > 0 then ranged := ranged+1
      let mut refs : Array Nat := #[]
      for k in c.getUsedConstantsAsSet.toList do
        if helpers.contains k then
          throw <| IO.userError s!"Unexpected compiler helper {k} in {c.name}"
        if let some num := ids[k]? then
          if k != c.name then refs := refs.push num
      let refIds := String.intercalate "," ((refs.qsort (· < ·)).toList.map toString)
      out.putStrLn s!"{m}\t{kindName c}\t{privateToUserName c.name}\t{start}\t{finish}\t{refIds}"
    out.flush
    IO.println s!"Indexed {recs.size} declarations, with {ranged} source locations."
