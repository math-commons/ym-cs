import LeanChecker
open Lean
#eval do
  replayFromImports `CrossColumnMoment
  IO.println "replayed CrossColumnMoment"
