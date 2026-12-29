import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSlabTail
  IO.println "replayed CrossSlabTail"
