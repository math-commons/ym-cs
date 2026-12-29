import LeanChecker
open Lean
#eval do
  replayFromImports `CrossColumn
  IO.println "replayed CrossColumn"
