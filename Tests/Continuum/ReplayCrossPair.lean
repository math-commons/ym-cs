import LeanChecker
open Lean
#eval do
  replayFromImports `CrossPair
  IO.println "replayed CrossPair"
