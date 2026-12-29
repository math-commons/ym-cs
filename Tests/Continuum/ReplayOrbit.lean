import LeanChecker
open Lean
#eval do
  replayFromImports `YMCSOrbit
  IO.println "replayed YMCSOrbit"
