import LeanChecker
open Lean
#eval do
  replayFromImports `CrossRatio
  IO.println "replayed CrossRatio"
