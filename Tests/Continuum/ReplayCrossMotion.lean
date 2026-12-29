import LeanChecker
open Lean
#eval do
  replayFromImports `CrossMotion
  IO.println "replayed CrossMotion"
