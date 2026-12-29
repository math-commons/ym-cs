import LeanChecker
open Lean
#eval do
  replayFromImports `CrossRows
  IO.println "replayed CrossRows"
