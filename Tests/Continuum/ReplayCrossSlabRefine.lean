import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSlabRefine
  IO.println "replayed CrossSlabRefine"
