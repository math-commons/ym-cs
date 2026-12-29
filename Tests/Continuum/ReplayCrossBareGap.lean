import LeanChecker
open Lean
#eval do
  replayFromImports `CrossBareGap
  IO.println "replayed CrossBareGap"
