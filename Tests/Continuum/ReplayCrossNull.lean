import LeanChecker
open Lean
#eval do
  replayFromImports `CrossNull
  IO.println "replayed CrossNull"
