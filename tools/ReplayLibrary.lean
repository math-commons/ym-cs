import Lean.Replay

/-!
Replay the project's constants over external libraries alone. No pre-existing
YM-CS object may be imported by the initial kernel environment. The input is
topologically sorted by the build script. The original LeanChecker per-module
mode is also available for checking imports in isolation.
-/
open Lean

#eval show IO Unit from do
  let roots ← IO.FS.lines "external.txt"
  let lines ← IO.FS.lines "library.txt"
  let mut target ← importModules (roots.map fun root => {module := root.toName}) {}
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut checked := 0
  let mut skipped := 0
  let mut copies := 0
  for line in lines do
    let name :: deps := line.splitOn " " | throw (IO.userError "empty module line")
    let m := name.toName
    let file ← findOLean m
    let (data, _) ← readModuleData file
    if data.isModule then throw (IO.userError s!"expected plain Lean object for {name}")
    let actual := (data.imports.map (·.module.toString)).toList.filter (· != "Init")
    unless actual == deps do throw (IO.userError s!"imports changed in {name}")
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      if ci matches .axiomInfo _ then throw (IO.userError s!"project axiom {ci.name}")
      if let some old := batch[ci.name]? <|> target.find? ci.name then
        -- Lean can generate the same equation theorem independently in sibling
        -- modules. Use Lean.Replay's compatibility test, then check the second
        -- proof too by giving it a fresh name in the scratch environment.
        let (.thmInfo a, .thmInfo b) := (ci, old)
          | throw (IO.userError s!"repeated non-theorem {ci.name} in {name}")
        unless a.name == b.name && a.type == b.type &&
               a.levelParams == b.levelParams && a.all == b.all do
          throw (IO.userError s!"incompatible duplicates for {ci.name} in {name}")
        copies := copies + 1
        let fresh := Name.num `YMCSReplayCopy copies
        if batch.contains fresh || target.contains fresh then throw (IO.userError "name collision")
        batch := batch.insert fresh (.thmInfo { a with name := fresh, all := [fresh] })
      else
        batch := batch.insert ci.name ci
    count := count + 1
    if count % 128 == 0 || count == lines.size then
      checked := checked + batch.size
      target ← target.replay batch
      batch := {}
      IO.println s!"replayed {count}/{lines.size} through {name}"
      (← IO.getStdout).flush
  IO.println s!"PASS {count} modules, {checked} constant records including {copies} repeated theorem records, {skipped} unsafe or partial skipped"
