import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay project modules in dependency order over the external imports.
A fresh elaborator environment per module keeps private matcher lemmas
in their original scopes. The checked kernel environment is threaded
through every module, retaining the full kernel names. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  unless names.contains `Graceful do throw (IO.userError "Missing root module")
  unless names.contains `TreeClasses do throw (IO.userError "Missing public statement")
  let project : List Name := [`TreeClasses, `SeparatorBound, `Pools, `Peeling, `TwoDensities, `EveryRoot, `DegreeTail, `Obstruction, `AverageRounding, `Move, `Repairs, `Distance]
  for name in project do
    unless names.contains name do throw (IO.userError s!"Missing module {name}")
  let mut imports : Array Import := #[]
  let mut batches : Array (Std.HashMap Name ConstantInfo) := #[]
  let mut done : NameSet := {}
  let mut skipped := 0
  let mut total := 0
  let mut seen : Std.HashMap Name ConstantInfo := {}
  for name in names do
    unless (`Graceful).isPrefixOf name || project.contains name do throw (IO.userError s!"Unexpected module {name}")
    if done.contains name then throw (IO.userError s!"Duplicate module {name}")
    let (data, _) ← readModuleData (← findOLean name)
    for imp in data.imports do
      if (`Graceful).isPrefixOf imp.module || project.contains imp.module then
        unless done.contains imp.module do
          throw (IO.userError s!"Missing or out-of-order import {imp.module} of {name}")
      else
        unless imports.any (fun s => s.module == imp.module) do
          imports := imports.push imp
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw (IO.userError s!"Unreplayed theorem {ci.name}")
        skipped := skipped + 1
      else
        if ci.isAxiom then throw (IO.userError s!"Project axiom {ci.name}")
        -- Sibling modules can each generate the same equation theorem.
        -- Accept one copy only if both the statement and the proof agree.
        if let some old := seen[ci.name]? then
          match old, ci with
          | .thmInfo a, .thmInfo b =>
            unless a == b do throw (IO.userError s!"Conflicting theorem {ci.name}")
            IO.println s!"Identical theorem generated twice: {ci.name}"
          | _, _ => throw (IO.userError s!"Duplicate declaration {ci.name}")
        else
          seen := seen.insert ci.name ci
          batch := batch.insert ci.name ci
    total := total + batch.size
    batches := batches.push batch
    done := done.insert name
  IO.println s!"Excluded {skipped} nonlogical compiler entries from replay."
  let base ← importModules imports {}
  let mut kernel := base.toKernelEnv
  for batch in batches do
    for (n, _) in batch.toList do
      if (kernel.find? n).isSome then throw (IO.userError s!"Already present before replay: {n}")
    let checked ← Environment.replay batch (Environment.ofKernelEnv kernel)
    kernel := checked.toKernelEnv
  for batch in batches do
    for (n, _) in batch.toList do
      unless (kernel.find? n).isSome do throw (IO.userError s!"Missing after replay: {n}")
  IO.println s!"Kernel replay accepted {total} project declarations from {names.length} modules."
  -- Use Lean's axiom collector on the six replayed roots. Every advertised
  -- theorem must have been visited in this same traversal.
  let finalEnv := Environment.ofKernelEnv kernel
  let root := `almost_all_trees_up_to_isomorphism
  let (_, a1) := ((CollectAxioms.collect root).run finalEnv).run {}
  let (_, a2) := ((CollectAxioms.collect `graceful_with_two_densities).run finalEnv).run a1
  let (_, a3) := ((CollectAxioms.collect `RandomTree.Prune.obstruction).run finalEnv).run a2
  let (_, a4) := ((CollectAxioms.collect `RandomTree.Rounding.round_average).run finalEnv).run a3
  let (_, a5) := ((CollectAxioms.collect `RandomTree.Prune.distance_bounds).run finalEnv).run a4
  let (_, audit) := ((CollectAxioms.collect `RandomTree.Prune.stability_by_edits).run finalEnv).run a5
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless audit.axioms.size == allowed.size && audit.axioms.all (allowed.contains ·) do
    throw (IO.userError s!"Unexpected axioms {audit.axioms}")
  let mut count := 0
  for line in (← IO.FS.readFile "Audit.lean").splitOn "\n" do
    if line.startsWith "#print axioms " then
      let n := (line.drop "#print axioms ".length).toName
      unless audit.visited.contains n do throw (IO.userError s!"Outside axiom traversal: {n}")
      unless ((seen[n]?).map ConstantInfo.isTheorem).getD false do
        throw (IO.userError s!"Not a project theorem: {n}")
      count := count + 1
  IO.println s!"Lean's axiom collector reached all {count} listed theorems from the six public theorems."
  IO.println s!"Axioms after kernel replay: {audit.axioms}"
