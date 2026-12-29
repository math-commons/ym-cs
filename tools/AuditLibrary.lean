import Lean
import YMCS

/-!
Check the loaded import graph and the transitive axiom dependencies of the
declarations supplied by these modules, including intermediate proofs.
The input lists local modules in topological order with their direct imports.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let lines ← IO.FS.lines "library.txt"
  let mut seen := 0
  let mut count := 0
  let mut thms := 0
  let mut skipped := 0
  for line in lines do
    let name :: deps := line.splitOn " " | throwError "empty module line"
    let some idx := env.getModuleIdx? name.toName | throwError "unloaded module {name}"
    let data := env.header.moduleData[idx.toNat]!
    let actual := (data.imports.map (·.module.toString)).toList.filter (· != "Init")
    unless actual == deps do
      throwError "unexpected imports of {name}: {actual}, expected {deps}"
    seen := seen + 1
    for ci in data.constants do
      if ci matches .axiomInfo _ then throwError "axiom declaration {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"skip {name} {ci.name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
        skipped := skipped + 1
        continue
      let deps ← collectAxioms ci.name
      for ax in deps do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{ci.name} uses {ax}"
      if ci matches .thmInfo _ then thms := thms + 1
      count := count + 1
  IO.println s!"PASS {seen} modules, {count} constant records, {thms} theorem records, {skipped} unsafe or partial skipped"
