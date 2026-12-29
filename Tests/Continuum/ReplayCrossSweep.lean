import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSweep
  IO.println "replayed CrossSweep"
