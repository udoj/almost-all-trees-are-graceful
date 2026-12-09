import Lean.Replay

/-! Follow project constants from the six public theorems through the compiled
proof terms. External imports are leaves of this traversal. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut db : Std.HashMap Name (Name × ConstantInfo) := {}
  for arg in args do
    let mod := arg.toName
    let (data,_) ← readModuleData (← findOLean mod)
    for ci in data.constants do
      unless ci.isUnsafe || ci.isPartial do
        db := db.insert ci.name (mod,ci)
  let root := `almost_all_trees_up_to_isomorphism
  unless db.contains root do throw (IO.userError "Missing main theorem")
  let mut pending : List Name := [root, `graceful_with_two_densities, `RandomTree.Prune.obstruction, `RandomTree.Rounding.round_average, `RandomTree.Prune.distance_bounds, `RandomTree.Prune.stability_by_edits]
  let mut seen : NameSet := {}
  repeat
    match pending with
    | [] => break
    | n :: rest =>
      pending := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some (mod,ci) := db[n]? | continue
      let mut deps : Array String := #[]
      for m in ci.getUsedConstantsAsSet do
        if db.contains m then
          pending := m :: pending
          deps := deps.push m.toString
      IO.println s!"{mod}\t{n}\t{String.intercalate " " deps.toList}"
