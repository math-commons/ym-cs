import LeanChecker
open Lean
#eval do
  replayFromImports `CrossCompare
  IO.println "replayed CrossCompare"
