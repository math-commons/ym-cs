import LeanChecker
open Lean
#eval do
  replayFromImports `CrossLine
  IO.println "replayed CrossLine"
