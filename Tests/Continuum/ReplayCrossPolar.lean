import LeanChecker
open Lean
#eval do
  replayFromImports `CrossPolar
  IO.println "replayed CrossPolar"
