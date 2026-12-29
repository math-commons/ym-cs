import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSlabPositive
  IO.println "replayed CrossSlabPositive"
