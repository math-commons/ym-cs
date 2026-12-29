import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSlabOp
  IO.println "replayed CrossSlabOp"
