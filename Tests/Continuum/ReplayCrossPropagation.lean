import LeanChecker
open Lean
#eval do
  replayFromImports `CrossPropagation
  IO.println "replayed CrossPropagation"
