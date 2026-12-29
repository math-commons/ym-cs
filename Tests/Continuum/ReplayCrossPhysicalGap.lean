import LeanChecker
open Lean
#eval do
  replayFromImports `CrossPhysicalGap
  IO.println "replayed CrossPhysicalGap"
