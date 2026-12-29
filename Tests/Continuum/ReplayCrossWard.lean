import LeanChecker
open Lean
#eval do
  replayFromImports `CrossWard
  IO.println "replayed CrossWard"
