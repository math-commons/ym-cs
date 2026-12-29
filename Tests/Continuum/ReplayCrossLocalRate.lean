import LeanChecker
open Lean
#eval do
  replayFromImports `CrossLocalRate
  IO.println "replayed CrossLocalRate"
