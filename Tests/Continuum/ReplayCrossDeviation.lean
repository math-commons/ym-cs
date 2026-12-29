import LeanChecker
open Lean
#eval do
  replayFromImports `CrossDeviation
  IO.println "replayed CrossDeviation"
