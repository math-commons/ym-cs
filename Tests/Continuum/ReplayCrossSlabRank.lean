import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSlabRank
  IO.println "replayed CrossSlabRank"
