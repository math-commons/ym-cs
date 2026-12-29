import LeanChecker
open Lean
#eval do
  replayFromImports `CrossWeighted
  IO.println "replayed CrossWeighted"
