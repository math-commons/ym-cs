import LeanChecker
open Lean
#eval do
  replayFromImports `CrossDirection
  IO.println "replayed CrossDirection"
