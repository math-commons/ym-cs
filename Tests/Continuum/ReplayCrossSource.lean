import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSource
  IO.println "replayed CrossSource"
