import LeanChecker
open Lean
#eval do
  replayFromImports `CrossList
  IO.println "replayed CrossList"
