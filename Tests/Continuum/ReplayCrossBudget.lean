import LeanChecker
open Lean
#eval do
  replayFromImports `CrossBudget
  IO.println "replayed CrossBudget"
