import LeanChecker
open Lean
#eval do
  replayFromImports `CrossNewton
  IO.println "replayed CrossNewton"
