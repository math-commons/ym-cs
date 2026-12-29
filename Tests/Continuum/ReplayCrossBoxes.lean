import LeanChecker
open Lean
#eval do
  replayFromImports `CrossBoxes
  IO.println "replayed CrossBoxes"
