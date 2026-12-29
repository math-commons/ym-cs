import LeanChecker
open Lean
#eval do
  replayFromImports `CrossFactor
  IO.println "replayed CrossFactor"
